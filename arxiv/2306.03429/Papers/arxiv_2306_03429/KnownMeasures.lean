module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
R. M. Khakimov, M. T. Makhammadaliev, and F. H. Haydarov, "New class of Gibbs measures for two
state Hard-Core model on a Cayley tree", arXiv:2306.03429 (v1), https://arxiv.org/abs/2306.03429.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2306_03429.AlternatingSystem
public import Papers.arxiv_2306_03429.BoundaryClassification
public import Papers.arxiv_2306_03429.CayleyTree
public import Papers.arxiv_2306_03429.HardCoreModel
public import Papers.arxiv_2306_03429.SplittingGibbsMeasure

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relation of Alternating Gibbs Measures to Known Classes

This module formalizes Section 4 and Definitions 3–7 of `arXiv:2306.03429v1` (`HC-2-AGM.tex`):
normal-subgroup periodic and weakly periodic fields and Splitting Gibbs Measures on $G_k$, the
$m = k$ translation-invariant specialization, the Bleher–Ganikhodjaev infinite-ray
construction, $G_k^{(2)}$-periodic fields (`m = r = 0`), and $H_A$-weakly periodic
fields of index $2$ with operator `\label{f3}` and invariant sets $I_1, I_2$.

## Main declarations

* `Papers.arxiv_2306_03429.IsNormalPeriodicField`, `IsNormalPeriodicMeasure`,
  `IsWeaklyPeriodicField`, `IsWeaklyPeriodicMeasure`: $\widehat{G}_k$-periodic and weakly periodic
  boundary fields and Splitting Gibbs Measures (Definitions 3–7).
* `Papers.arxiv_2306_03429.altField_self_true`, `tiFixedEq_of_altSol_self`,
  `altField_eq_tiSol_of_altSol_self`, `altMeasure_self_eq_tiGibbsMeasure`: specialization $m = k$
  recovering `tiGibbsMeasure`.
* `Papers.arxiv_2306_03429.pathVert`, `isLeftOfPath`, `isRightOfPath`, `bgField`,
  `isBoundaryField_bgField_tiSol`, `bgField_unique_of_isBoundaryField`,
  `bgMeasure_eq_tiGibbsMeasure`: Bleher–Ganikhodjaev ray construction and uniqueness.
* `Papers.arxiv_2306_03429.evenSubgroup`, `evenPeriodicField`,
  `evenPeriodicField_eq_prod_directSucc`, `isBoundaryField_evenPeriodicField_halfTree`,
  `isNormalPeriodicMeasure_altMeasure_zero_zero`: $G_k^{(2)}$-periodic fields and `m = r = 0`.
* `Papers.arxiv_2306_03429.subgrpA`, `weakPerOp`, `weakPerFieldA`, `weakPerOp_mem_I1`,
  `weakPerOp_mem_I2`, `weakPerOp_fixed_I1_iff`, `weakPerOp_fixed_I2_iff`,
  `isBoundaryField_weakPerFieldA_halfTree`, `isWeaklyPeriodicMeasure_weakPerFieldA`,
  `weakPerFieldA_halfTree_child_counts`: $H_A$-weakly periodic fields and $I_1, I_2$.

## Source correspondence

Formalizes `HC-2-AGM.tex` lines 179–193 (Definitions 3–5) and lines 773–930 (Section 4,
Definitions 6–7, equations `\label{f1}`, and `\label{f3}`) of `arXiv:2306.03429v1`.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2306_03429

/-! ### Section 1: Normal-Subgroup Periodic and Weakly Periodic Fields and Measures -/

/-- A collection `z : CayleyGroup k → ℝ` is `N`-periodic if it is invariant under left
multiplication by elements of `N`. -/
def IsNormalPeriodicField {k : ℕ} (N : Subgroup (CayleyGroup k)) (z : CayleyGroup k → ℝ) : Prop :=
  ∀ y ∈ N, ∀ x : CayleyGroup k, z (y * x) = z x

/-- Definitional expansion of `IsNormalPeriodicField`. -/
theorem isNormalPeriodicField_def {k : ℕ} (N : Subgroup (CayleyGroup k)) (z : CayleyGroup k → ℝ) :
    IsNormalPeriodicField N z = ∀ y ∈ N, ∀ x : CayleyGroup k, z (y * x) = z x := by rfl

/-- Unfolding characterization of `IsNormalPeriodicField`. -/
@[simp, grind =]
theorem isNormalPeriodicField_iff {k : ℕ} (N : Subgroup (CayleyGroup k)) (z : CayleyGroup k → ℝ) :
    IsNormalPeriodicField N z ↔ ∀ y ∈ N, ∀ x : CayleyGroup k, z (y * x) = z x := Iff.rfl

/-- A collection `z : CayleyGroup k → ℝ` is `G_k`-periodic (`N = ⊤`) iff it is constant. -/
theorem isNormalPeriodicField_top_iff {k : ℕ} (z : CayleyGroup k → ℝ) :
    IsNormalPeriodicField ⊤ z ↔ ∀ x : CayleyGroup k, z x = z 1 := by
  rw [isNormalPeriodicField_iff]
  exact ⟨fun h x ↦ by simpa using h x (Subgroup.mem_top x) 1,
    fun h y _ x ↦ (h (y * x)).trans (h x).symm⟩

/-- A collection `z : CayleyGroup k → ℝ` is `N`-weakly periodic if on every non-identity vertex
`x ≠ 1`, `z x` depends only on the `N`-cosets of `x` and `parent x`. -/
def IsWeaklyPeriodicField {k : ℕ} (N : Subgroup (CayleyGroup k)) (z : CayleyGroup k → ℝ) : Prop :=
  ∃ f : (CayleyGroup k ⧸ N) → (CayleyGroup k ⧸ N) → ℝ,
    ∀ x : CayleyGroup k, x ≠ 1 → z x = f (QuotientGroup.mk x) (QuotientGroup.mk (parent x))

/-- Definitional expansion of `IsWeaklyPeriodicField`. -/
theorem isWeaklyPeriodicField_def {k : ℕ} (N : Subgroup (CayleyGroup k)) (z : CayleyGroup k → ℝ) :
    IsWeaklyPeriodicField N z = ∃ f : (CayleyGroup k ⧸ N) → (CayleyGroup k ⧸ N) → ℝ,
      ∀ x : CayleyGroup k, x ≠ 1 → z x = f (QuotientGroup.mk x) (QuotientGroup.mk (parent x)) := by
  rfl

/-- Unfolding characterization of `IsWeaklyPeriodicField`. -/
@[simp, grind =]
theorem isWeaklyPeriodicField_iff {k : ℕ} (N : Subgroup (CayleyGroup k)) (z : CayleyGroup k → ℝ) :
    IsWeaklyPeriodicField N z ↔ ∃ f : (CayleyGroup k ⧸ N) → (CayleyGroup k ⧸ N) → ℝ,
      ∀ x : CayleyGroup k, x ≠ 1 → z x = f (QuotientGroup.mk x) (QuotientGroup.mk (parent x)) :=
  Iff.rfl

/-- A Splitting Gibbs Measure `μ` is `N`-periodic if it corresponds to an
`N`-periodic boundary field `z` pulled back to `HalfTree k` via `halfTreeToCayley k`. -/
def IsNormalPeriodicMeasure {k : ℕ} (N : Subgroup (CayleyGroup k)) {lam : ℝ} (hlam : 0 < lam)
    (μ : Measure (HalfTree k → Bool)) : Prop :=
  ∃ z : CayleyGroup k → ℝ, ∃ hz : IsBoundaryField k lam (z ∘ halfTreeToCayley k),
    IsNormalPeriodicField N z ∧ μ = splittingGibbsMeasure k lam (z ∘ halfTreeToCayley k) hlam hz

/-- Definitional expansion of `IsNormalPeriodicMeasure`. -/
theorem isNormalPeriodicMeasure_def {k : ℕ} (N : Subgroup (CayleyGroup k)) {lam : ℝ}
    (hlam : 0 < lam) (μ : Measure (HalfTree k → Bool)) :
    IsNormalPeriodicMeasure N hlam μ = ∃ z, ∃ hz : IsBoundaryField k lam (z ∘ halfTreeToCayley k),
      IsNormalPeriodicField N z ∧
        μ = splittingGibbsMeasure k lam (z ∘ halfTreeToCayley k) hlam hz := by rfl

/-- Unfolding characterization of `IsNormalPeriodicMeasure`. -/
@[simp, grind =]
theorem isNormalPeriodicMeasure_iff {k : ℕ} (N : Subgroup (CayleyGroup k)) {lam : ℝ}
    (hlam : 0 < lam) (μ : Measure (HalfTree k → Bool)) :
    IsNormalPeriodicMeasure N hlam μ ↔ ∃ z, ∃ hz : IsBoundaryField k lam (z ∘ halfTreeToCayley k),
      IsNormalPeriodicField N z ∧
        μ = splittingGibbsMeasure k lam (z ∘ halfTreeToCayley k) hlam hz := Iff.rfl

/-- A Splitting Gibbs Measure `μ` is `N`-weakly periodic if it corresponds to an
`N`-weakly periodic boundary field `z` pulled back to `HalfTree k` via `halfTreeToCayley k`. -/
def IsWeaklyPeriodicMeasure {k : ℕ} (N : Subgroup (CayleyGroup k)) {lam : ℝ} (hlam : 0 < lam)
    (μ : Measure (HalfTree k → Bool)) : Prop :=
  ∃ z : CayleyGroup k → ℝ, ∃ hz : IsBoundaryField k lam (z ∘ halfTreeToCayley k),
    IsWeaklyPeriodicField N z ∧ μ = splittingGibbsMeasure k lam (z ∘ halfTreeToCayley k) hlam hz

/-- Definitional expansion of `IsWeaklyPeriodicMeasure`. -/
theorem isWeaklyPeriodicMeasure_def {k : ℕ} (N : Subgroup (CayleyGroup k)) {lam : ℝ}
    (hlam : 0 < lam) (μ : Measure (HalfTree k → Bool)) :
    IsWeaklyPeriodicMeasure N hlam μ = ∃ z, ∃ hz : IsBoundaryField k lam (z ∘ halfTreeToCayley k),
      IsWeaklyPeriodicField N z ∧
        μ = splittingGibbsMeasure k lam (z ∘ halfTreeToCayley k) hlam hz := by rfl

/-- Unfolding characterization of `IsWeaklyPeriodicMeasure`. -/
@[simp, grind =]
theorem isWeaklyPeriodicMeasure_iff {k : ℕ} (N : Subgroup (CayleyGroup k)) {lam : ℝ}
    (hlam : 0 < lam) (μ : Measure (HalfTree k → Bool)) :
    IsWeaklyPeriodicMeasure N hlam μ ↔ ∃ z, ∃ hz : IsBoundaryField k lam (z ∘ halfTreeToCayley k),
      IsWeaklyPeriodicField N z ∧
        μ = splittingGibbsMeasure k lam (z ∘ halfTreeToCayley k) hlam hz := Iff.rfl

/-- A Splitting Gibbs Measure is `⊤`-periodic iff it is translation-invariant. -/
theorem isNormalPeriodicMeasure_top_iff_isTranslationInvariantMeasure {k : ℕ} {lam : ℝ}
    (hlam : 0 < lam) (μ : Measure (HalfTree k → Bool)) :
    IsNormalPeriodicMeasure ⊤ hlam μ ↔ IsTranslationInvariantMeasure hlam μ := by
  refine ⟨?_, fun hti ↦ ?_⟩
  · rintro ⟨z, hz, hper, rfl⟩
    exact ⟨z ∘ halfTreeToCayley k, hz, (isTranslationInvariantField_iff _).mpr
      ⟨z 1, fun x ↦ (isNormalPeriodicField_top_iff z).mp hper (halfTreeToCayley k x)⟩, rfl⟩
  · rw [(isTranslationInvariantMeasure_iff_eq_tiGibbsMeasure hlam μ).mp hti, tiGibbsMeasure_def]
    exact ⟨fun _ ↦ tiSol k lam, isBoundaryField_const_tiSol k hlam, fun _ _ _ ↦ rfl, rfl⟩

/-! ### Section 2: Translation-Invariant Specialization `m = k` -/

/-- When `m = k`, every vertex of `HalfTree k` receives color `true` under `altColor k k r true`. -/
@[simp, grind =]
theorem altColor_self_true (k r : ℕ) (x : HalfTree k) : altColor k k r true x = true := by
  induction x with | nil => simp | cons i t ih => simp [ih, i.2]

/-- When `m = k`, `altField k k r true h l` is constantly equal to `h`. -/
@[simp, grind =]
theorem altField_self_true (k r : ℕ) (h l : ℝ) (x : HalfTree k) :
    altField k k r true h l x = h := by
  rw [altField_def, altColor_self_true, ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)]

/-- When `m = k`, `altField k k r true h l` is translation-invariant on `HalfTree k`. -/
theorem isTranslationInvariantField_altField_self (k r : ℕ) (h l : ℝ) :
    IsTranslationInvariantField (altField k k r true h l) :=
  (isTranslationInvariantField_iff _).mpr ⟨h, altField_self_true k r h l⟩

/-- Any positive solution `(h, l)` of `AltSol k k r lam h l` gives `TiFixedEq k lam h`. -/
theorem tiFixedEq_of_altSol_self {k r : ℕ} {lam h l : ℝ} (hsol : AltSol k k r lam h l) :
    TiFixedEq k lam h := by
  rcases (altSol_iff k k r lam h l).1 hsol with ⟨hh, _, heq_h, _⟩
  rw [Nat.sub_self, pow_zero, mul_one] at heq_h; exact ⟨hh, heq_h⟩

/-- For `lam > 0`, any solution `(h, l)` of `AltSol k k r lam h l` satisfies `h = tiSol k lam`. -/
theorem eq_tiSol_of_altSol_self {k r : ℕ} {lam h l : ℝ} (hlam : 0 < lam)
    (hsol : AltSol k k r lam h l) : h = tiSol k lam :=
  tiSol_unique hlam (tiFixedEq_of_altSol_self hsol)

/-- For `lam > 0` and `AltSol k k r lam h l`, `altField k k r true h l = fun _ ↦ tiSol k lam`. -/
theorem altField_eq_tiSol_of_altSol_self {k r : ℕ} {lam h l : ℝ} (hlam : 0 < lam)
    (hsol : AltSol k k r lam h l) : altField k k r true h l = fun _ ↦ tiSol k lam :=
  funext fun x ↦ (altField_self_true k r h l x).trans (eq_tiSol_of_altSol_self hlam hsol)

/-- When `m = k`, `altMeasure k k r hlam le_rfl hr h l hsol` coincides with
`tiGibbsMeasure k hlam`. -/
theorem altMeasure_self_eq_tiGibbsMeasure {k r : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hr : r ≤ k) (h l : ℝ) (hsol : AltSol k k r lam h l) :
    altMeasure k k r hlam le_rfl hr h l hsol = tiGibbsMeasure k hlam := by
  rw [altMeasure_def, tiGibbsMeasure_def]
  have hz := altField_eq_tiSol_of_altSol_self hlam hsol
  exact splittingGibbsMeasure_unique hlam _ fun n σ_n ↦ by
    rw [splittingGibbsMeasure_cylinder]; simp_rw [hz]

/-! ### Section 3: Bleher–Ganikhodjaev Path Construction -/

/-- The depth-`n` vertex along an infinite ray `π : ℕ → Fin k` in `HalfTree k`. -/
def pathVert {k : ℕ} (π : ℕ → Fin k) : ℕ → HalfTree k
  | 0 => []
  | n + 1 => π n :: pathVert π n

/-- Base vertex of `pathVert` at depth `0`. -/
@[simp, grind =]
theorem pathVert_zero {k : ℕ} (π : ℕ → Fin k) : pathVert π 0 = [] := by rfl

/-- Successor step of `pathVert` at depth `n + 1`. -/
@[simp, grind =]
theorem pathVert_succ {k : ℕ} (π : ℕ → Fin k) (n : ℕ) :
    pathVert π (n + 1) = π n :: pathVert π n := by rfl

/-- The depth-`n` ray vertex `pathVert π n` has length `n`. -/
@[simp, grind =]
theorem length_pathVert {k : ℕ} (π : ℕ → Fin k) (n : ℕ) : (pathVert π n).length = n := by
  induction n with | zero => simp | succ n ih => simp [ih]

/-- Reversing `pathVert π n` lists `[π 0, ..., π (n - 1)]` from the root down. -/
theorem reverse_pathVert {k : ℕ} (π : ℕ → Fin k) (n : ℕ) :
    (pathVert π n).reverse = (List.range n).map π := by
  induction n with | zero => simp | succ n ih => simp [List.range_succ, ih]

/-- Boolean predicate testing whether `x : HalfTree k` lies strictly to the left of ray `π`. -/
def isLeftOfPath {k : ℕ} (π : ℕ → Fin k) : HalfTree k → Bool
  | [] => false
  | i :: x => isLeftOfPath π x || (decide (x = pathVert π x.length) && decide (i < π x.length))

/-- The root `[]` is not strictly to the left of any ray `π`. -/
@[simp, grind =]
theorem isLeftOfPath_nil {k : ℕ} (π : ℕ → Fin k) : isLeftOfPath π [] = false := by rfl

/-- Step rule for `isLeftOfPath` on a child `i :: x`. -/
@[simp, grind =]
theorem isLeftOfPath_cons {k : ℕ} (π : ℕ → Fin k) (i : Fin k) (x : HalfTree k) :
    isLeftOfPath π (i :: x) =
      (isLeftOfPath π x || (decide (x = pathVert π x.length) && decide (i < π x.length))) := by rfl

/-- Boolean predicate testing whether `x : HalfTree k` lies strictly to the right of ray `π`. -/
def isRightOfPath {k : ℕ} (π : ℕ → Fin k) : HalfTree k → Bool
  | [] => false
  | i :: x => isRightOfPath π x || (decide (x = pathVert π x.length) && decide (π x.length < i))

/-- The root `[]` is not strictly to the right of any ray `π`. -/
@[simp, grind =]
theorem isRightOfPath_nil {k : ℕ} (π : ℕ → Fin k) : isRightOfPath π [] = false := by rfl

/-- Step rule for `isRightOfPath` on a child `i :: x`. -/
@[simp, grind =]
theorem isRightOfPath_cons {k : ℕ} (π : ℕ → Fin k) (i : Fin k) (x : HalfTree k) :
    isRightOfPath π (i :: x) =
      (isRightOfPath π x || (decide (x = pathVert π x.length) && decide (π x.length < i))) := by rfl

/-- No ray vertex `pathVert π n` lies strictly to the left of `π`. -/
@[simp, grind =]
theorem isLeftOfPath_pathVert {k : ℕ} (π : ℕ → Fin k) (n : ℕ) :
    isLeftOfPath π (pathVert π n) = false := by
  induction n with | zero => simp | succ n ih => simp [ih]

/-- No ray vertex `pathVert π n` lies strictly to the right of `π`. -/
@[simp, grind =]
theorem isRightOfPath_pathVert {k : ℕ} (π : ℕ → Fin k) (n : ℕ) :
    isRightOfPath π (pathVert π n) = false := by
  induction n with | zero => simp | succ n ih => simp [ih]

private lemma lex_append_singleton_of_length_eq {α : Type*} [LT α] {u v : List α}
    (hlen : u.length = v.length) (a b : α) :
    List.Lex (· < ·) (u ++ [a]) (v ++ [b]) ↔ List.Lex (· < ·) u v ∨ (u = v ∧ a < b) := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil =>
      simp only [List.nil_append, true_and]
      refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun h ↦ by cases h) List.Lex.rel⟩
      cases h with | rel hab => exact Or.inr hab | cons h => cases h
    | cons _ _ => simp at hlen
  | cons x u' ih =>
    cases v with
    | nil => simp at hlen
    | cons y v' =>
      have hlen' : u'.length = v'.length := by simpa using hlen
      simp only [List.cons_append, List.cons.injEq]
      refine ⟨fun h ↦ ?_, ?_⟩
      · cases h with
        | rel hxy => exact Or.inl (List.Lex.rel hxy)
        | cons hlex =>
          exact ((ih hlen').1 hlex).elim (Or.inl ∘ List.Lex.cons)
            fun ⟨rfl, hab⟩ ↦ Or.inr ⟨⟨rfl, rfl⟩, hab⟩
      · rintro (h | ⟨⟨rfl, rfl⟩, hab⟩)
        · cases h with
          | rel hxy => exact List.Lex.rel hxy
          | cons huv => exact List.Lex.cons ((ih hlen').2 (Or.inl huv))
        · exact List.Lex.cons ((ih hlen').2 (Or.inr ⟨rfl, hab⟩))

/-- `isLeftOfPath π x` holds iff `x.reverse` is lexicographically smaller than
`[π 0, ..., π (x.length - 1)]`. -/
theorem isLeftOfPath_eq_true_iff_lex {k : ℕ} (π : ℕ → Fin k) (x : HalfTree k) :
    isLeftOfPath π x = true ↔ List.Lex (· < ·) x.reverse ((List.range x.length).map π) := by
  rw [← reverse_pathVert]
  induction x with
  | nil =>
    simp only [isLeftOfPath_nil, Bool.false_eq_true, List.reverse_nil, List.length_nil,
      pathVert_zero, false_iff]; rintro ⟨⟩
  | cons i t ih =>
    have hlen : t.reverse.length = (pathVert π t.length).reverse.length := by simp
    rw [isLeftOfPath_cons, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      ih, List.reverse_cons, List.length_cons, pathVert_succ, List.reverse_cons,
      lex_append_singleton_of_length_eq hlen, List.reverse_inj]

/-- `isRightOfPath π x` holds iff `[π 0, ..., π (x.length - 1)]` is lexicographically smaller than
`x.reverse`. -/
theorem isRightOfPath_eq_true_iff_lex {k : ℕ} (π : ℕ → Fin k) (x : HalfTree k) :
    isRightOfPath π x = true ↔ List.Lex (· < ·) ((List.range x.length).map π) x.reverse := by
  rw [← reverse_pathVert]
  induction x with
  | nil =>
    simp only [isRightOfPath_nil, Bool.false_eq_true, List.reverse_nil, List.length_nil,
      pathVert_zero, false_iff]; rintro ⟨⟩
  | cons i t ih =>
    have hlen : (pathVert π t.length).reverse.length = t.reverse.length := by simp
    rw [isRightOfPath_cons, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      decide_eq_true_eq, ih, List.reverse_cons, List.length_cons, pathVert_succ, List.reverse_cons,
      lex_append_singleton_of_length_eq hlen, List.reverse_inj, eq_comm]

/-- Bleher–Ganikhodjaev boundary field `z^π` associated with an infinite ray `π` on
`HalfTree k`: `l` strictly to the left of `π`, and `h` on or to the right of `π`. -/
def bgField (k : ℕ) (π : ℕ → Fin k) (h l : ℝ) (x : HalfTree k) : ℝ :=
  if isLeftOfPath π x then l else h

/-- Unfolding equation for `bgField`. -/
theorem bgField_def (k : ℕ) (π : ℕ → Fin k) (h l : ℝ) (x : HalfTree k) :
    bgField k π h l x = if isLeftOfPath π x then l else h := by rfl

/-- At the root `[]`, `bgField` takes the value `h`. -/
@[simp, grind =]
theorem bgField_nil {k : ℕ} (π : ℕ → Fin k) (h l : ℝ) : bgField k π h l [] = h := by
  simp [bgField_def]

/-- Along the ray `π` itself, `bgField` takes the value `h`. -/
@[simp, grind =]
theorem bgField_pathVert {k : ℕ} (π : ℕ → Fin k) (h l : ℝ) (n : ℕ) :
    bgField k π h l (pathVert π n) = h := by simp [bgField_def]

/-- When `h = l`, `bgField k π h h` is the constant field `h`. -/
@[simp, grind =]
theorem bgField_same (k : ℕ) (π : ℕ → Fin k) (c : ℝ) (x : HalfTree k) :
    bgField k π c c x = c := by simp [bgField_def]

/-- On any vertex strictly to the right of `π`, `bgField` takes the value `h`. -/
theorem bgField_of_isRightOfPath {k : ℕ} {π : ℕ → Fin k} {h l : ℝ} {x : HalfTree k}
    (hx : isRightOfPath π x = true) : bgField k π h l x = h := by
  have hnot : isLeftOfPath π x = false := by
    induction x with
    | nil => simp
    | cons i t ih =>
      rw [isRightOfPath_cons, Bool.or_eq_true] at hx; rw [isLeftOfPath_cons]
      rcases hx with hrt | hpath
      · have hne : t ≠ pathVert π t.length := fun heq ↦ by
          rw [heq, isRightOfPath_pathVert] at hrt; cases hrt
        simp [ih hrt, hne]
      · rw [Bool.and_eq_true] at hpath
        have heq : t = pathVert π t.length := of_decide_eq_true hpath.1
        have hleft_t : isLeftOfPath π t = false := by
          conv_lhs => rw [heq]; exact isLeftOfPath_pathVert π t.length
        simp [hleft_t, lt_asymm (of_decide_eq_true hpath.2)]
  simp [bgField_def, hnot]

/-- For `lam > 0`, `bgField k π (tiSol k lam) (tiSol k lam)` satisfies `IsBoundaryField k lam`. -/
theorem isBoundaryField_bgField_tiSol {k : ℕ} (π : ℕ → Fin k) {lam : ℝ} (hlam : 0 < lam) :
    IsBoundaryField k lam (bgField k π (tiSol k lam) (tiSol k lam)) := by
  rw [isBoundaryField_iff]
  refine ⟨fun _ ↦ by simp [tiSol_pos hlam], fun _ ↦ ?_⟩
  simp only [bgField_same, Finset.prod_const, card_halfSucc]; exact tiSol_eq hlam

private lemma card_fin_lt {k : ℕ} (a : Fin k) :
    (Finset.univ.filter fun i : Fin k ↦ i < a).card = a.1 := by
  have himg : (Finset.univ.filter fun i : Fin k ↦ i < a) =
      Finset.univ.image (Fin.castLE a.2.le) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.lt_def]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective a.2.le), Finset.card_fin]

/-- Unconditional uniqueness of `bgField`: for any ray `π` and `lam > 0`, if `bgField k π h l`
satisfies `IsBoundaryField k lam`, then `h = tiSol k lam` and `bgField k π h l` coincides with
`fun _ ↦ tiSol k lam`. -/
theorem bgField_eq_tiSol_of_isBoundaryField {k : ℕ} {π : ℕ → Fin k} {lam h l : ℝ}
    (hlam : 0 < lam) (hz : IsBoundaryField k lam (bgField k π h l)) :
    h = tiSol k lam ∧ bgField k π h l = fun _ ↦ tiSol k lam := by
  rcases (isBoundaryField_iff k lam _).1 hz with ⟨hpos, heq⟩
  by_cases hex : ∃ n : ℕ, 0 < (π n).1
  · obtain ⟨n, hn⟩ := hex
    let xL : HalfTree k := ⟨0, lt_trans hn (π n).2⟩ :: pathVert π n
    have hxL : isLeftOfPath π xL = true := by simp [xL, Fin.lt_def, hn]
    have hl_pos : 0 < l := by simpa [bgField_def, hxL] using hpos xL
    have hl_eq : l = (1 + lam * l)⁻¹ ^ k := by
      have h1 := heq xL
      have hsucc : ∀ y ∈ halfSucc xL, bgField k π h l y = l := fun y hy ↦ by
        rcases mem_halfSucc.1 hy with ⟨j, rfl⟩; simp [bgField_def, hxL]
      rw [Finset.prod_congr rfl fun y hy ↦ by rw [hsucc y hy]] at h1
      simpa [bgField_def, hxL, card_halfSucc] using h1
    have hl_ti : l = tiSol k lam := tiSol_unique hlam ⟨hl_pos, hl_eq⟩
    have hh_pos : 0 < h := by simpa using hpos (pathVert π n)
    have h1l_pos : 0 < 1 + lam * l := by nlinarith
    have h1h_pos : 0 < 1 + lam * h := by nlinarith
    have hp := heq (pathVert π n)
    rw [bgField_pathVert, halfSucc_def,
      Finset.prod_image (fun _ _ _ _ h ↦ (List.cons.inj h).1)] at hp
    have hchild : ∀ j : Fin k, (1 + lam * bgField k π h l (j :: pathVert π n))⁻¹ =
        if j < π n then (1 + lam * l)⁻¹ else (1 + lam * h)⁻¹ := fun j ↦ by
      simp only [bgField_def, isLeftOfPath_cons, isLeftOfPath_pathVert, Bool.false_or,
        length_pathVert, decide_true, Bool.true_and, decide_eq_true_eq]
      split_ifs <;> rfl
    simp_rw [hchild] at hp
    have hcompl_card : (Finset.univ.filter fun j : Fin k ↦ ¬ j < π n).card = k - (π n).1 := by
      have hc : (Finset.univ.filter fun j : Fin k ↦ ¬ j < π n) =
          (Finset.univ.filter fun j : Fin k ↦ j < π n)ᶜ := by ext j; simp
      rw [hc, Finset.card_compl, card_fin_lt (π n), Fintype.card_fin]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, card_fin_lt (π n), hcompl_card] at hp
    have hl_split : l = (1 + lam * l)⁻¹ ^ (π n).1 * (1 + lam * l)⁻¹ ^ (k - (π n).1) := by
      rw [← pow_add, Nat.add_sub_of_le (π n).2.le, ← hl_eq]
    have hrem : k - (π n).1 ≠ 0 := by have := (π n).2; omega
    have hhl : h = l := by
      rcases lt_trichotomy h l with hlt | rfl | hgt
      · have hpow := pow_lt_pow_left₀ (inv_strictAnti₀ h1h_pos (by nlinarith))
          (inv_pos.2 h1l_pos).le hrem
        linarith [mul_lt_mul_of_pos_left hpow (pow_pos (inv_pos.2 h1l_pos) (π n).1)]
      · rfl
      · have hpow := pow_lt_pow_left₀ (inv_strictAnti₀ h1l_pos (by nlinarith))
          (inv_pos.2 h1h_pos).le hrem
        linarith [mul_lt_mul_of_pos_left hpow (pow_pos (inv_pos.2 h1l_pos) (π n).1)]
    exact ⟨hhl.trans hl_ti, funext fun x ↦ by rw [hhl, bgField_same, hl_ti]⟩
  · push Not at hex
    have hno_left : ∀ x : HalfTree k, isLeftOfPath π x = false := fun x ↦ by
      induction x with
      | nil => simp
      | cons j t ih =>
        have hj0 : ¬ j < π t.length := by
          rw [Fin.lt_def, Nat.le_zero.1 (hex t.length)]; exact Nat.not_lt_zero j.1
        simp [ih, hj0]
    have hconst : ∀ x : HalfTree k, bgField k π h l x = h := fun x ↦ by
      simp [bgField_def, hno_left x]
    have hh_eq : h = (1 + lam * h)⁻¹ ^ k := by
      have h0 := heq []; simp only [hconst, Finset.prod_const, card_halfSucc] at h0; exact h0
    have hh_ti : h = tiSol k lam := tiSol_unique hlam ⟨by simpa [hconst []] using hpos [], hh_eq⟩
    exact ⟨hh_ti, funext fun x ↦ (hconst x).trans hh_ti⟩

/-- Uniqueness of parameters `(h, l)` in `bgField` when `∃ n, 0 < (π n).1`. -/
theorem bgField_unique_of_isBoundaryField {k : ℕ} {π : ℕ → Fin k} {lam h l : ℝ}
    (hlam : 0 < lam) (hz : IsBoundaryField k lam (bgField k π h l))
    (hleft : ∃ n : ℕ, 0 < (π n).1) : h = tiSol k lam ∧ l = tiSol k lam := by
  obtain ⟨hh, hfun⟩ := bgField_eq_tiSol_of_isBoundaryField hlam hz
  obtain ⟨n, hn⟩ := hleft
  let xL : HalfTree k := ⟨0, lt_trans hn (π n).2⟩ :: pathVert π n
  have hxL : isLeftOfPath π xL = true := by simp [xL, Fin.lt_def, hn]
  have hl : bgField k π h l xL = tiSol k lam := congrFun hfun xL
  rw [bgField_def, ite_eq_left_iff.mpr (fun hne ↦ absurd hxL hne)] at hl
  exact ⟨hh, hl⟩

/-- Any Bleher–Ganikhodjaev boundary field `bgField k π h l` satisfying `IsBoundaryField k lam`
induces `tiGibbsMeasure k hlam`. -/
theorem bgMeasure_eq_tiGibbsMeasure {k : ℕ} {π : ℕ → Fin k} {lam h l : ℝ}
    (hlam : 0 < lam) (hz : IsBoundaryField k lam (bgField k π h l)) :
    splittingGibbsMeasure k lam (bgField k π h l) hlam hz = tiGibbsMeasure k hlam := by
  rw [tiGibbsMeasure_def]
  have hfun := (bgField_eq_tiSol_of_isBoundaryField hlam hz).2
  exact splittingGibbsMeasure_unique hlam _ fun n σ_n ↦ by
    rw [splittingGibbsMeasure_cylinder]; simp_rw [hfun]

/-! ### Section 4: $G_k^{(2)}$-Periodic Subgroup and the `m = r = 0` Case -/

/-- Parity homomorphism `CayleyGroup k →* Multiplicative (ZMod 2)` sending every canonical
generator `gen i` to `Multiplicative.ofAdd 1`. -/
def wordLenParityHom (k : ℕ) : CayleyGroup k →* Multiplicative (ZMod 2) :=
  CayleyGroup.lift (fun _ ↦ Multiplicative.ofAdd 1) fun _ ↦ rfl

/-- Definitional expansion of `wordLenParityHom`. -/
theorem wordLenParityHom_def (k : ℕ) :
    wordLenParityHom k = CayleyGroup.lift (fun _ ↦ Multiplicative.ofAdd 1) fun _ ↦ rfl := by rfl

private lemma list_prod_const_ofAdd_one {α : Type*} (l : List α) :
    (l.map fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)).prod =
      Multiplicative.ofAdd ((l.length : ℕ) : ZMod 2) := by
  induction l with
  | nil => rfl
  | cons _ t ih =>
    rw [List.map_cons, List.prod_cons, ih, ← ofAdd_add, List.length_cons, Nat.cast_add,
      Nat.cast_one, add_comm]

/-- Evaluation of `wordLenParityHom` in terms of `wordLen`. -/
@[simp, grind =]
theorem wordLenParityHom_apply {k : ℕ} (x : CayleyGroup k) :
    wordLenParityHom k x = Multiplicative.ofAdd ((wordLen x : ℕ) : ZMod 2) := by
  rw [wordLenParityHom, CayleyGroup.lift_def, wordLen_def, list_prod_const_ofAdd_one]

/-- The index-$2$ subgroup $G_k^{(2)}$ of `CayleyGroup k` of elements of even `wordLen`. -/
def evenSubgroup (k : ℕ) : Subgroup (CayleyGroup k) := (wordLenParityHom k).ker

/-- Definitional expansion of `evenSubgroup`. -/
theorem evenSubgroup_def (k : ℕ) : evenSubgroup k = (wordLenParityHom k).ker := by rfl

/-- The even-word-length subgroup $G_k^{(2)}$ is normal in `CayleyGroup k`. -/
instance instNormalEvenSubgroup (k : ℕ) : (evenSubgroup k).Normal := (wordLenParityHom k).normal_ker

/-- The even-word-length subgroup $G_k^{(2)}$ has finite index in `CayleyGroup k`. -/
instance instFiniteIndexEvenSubgroup (k : ℕ) : (evenSubgroup k).FiniteIndex :=
  Subgroup.finiteIndex_ker (wordLenParityHom k)

/-- Membership in `evenSubgroup k` holds iff `wordLen x % 2 = 0`. -/
@[simp, grind =]
theorem mem_evenSubgroup_iff {k : ℕ} {x : CayleyGroup k} :
    x ∈ evenSubgroup k ↔ wordLen x % 2 = 0 := by
  rw [evenSubgroup, MonoidHom.mem_ker, wordLenParityHom_apply]
  change Multiplicative.ofAdd ((wordLen x : ℕ) : ZMod 2) = Multiplicative.ofAdd 0 ↔ _
  rw [Multiplicative.ofAdd.injective.eq_iff, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

/-- Computable decidability of membership in `evenSubgroup k`. -/
instance instDecidableMemEvenSubgroup (k : ℕ) : DecidablePred (· ∈ evenSubgroup k) :=
  fun _ ↦ decidable_of_iff (_ % 2 = 0) mem_evenSubgroup_iff.symm

/-- The $G_k^{(2)}$-periodic field on `CayleyGroup k` (`h` on even words, `l` on odd words). -/
def evenPeriodicField (k : ℕ) (h l : ℝ) (x : CayleyGroup k) : ℝ :=
  if x ∈ evenSubgroup k then h else l

/-- Unfolding equation for `evenPeriodicField`. -/
theorem evenPeriodicField_def (k : ℕ) (h l : ℝ) (x : CayleyGroup k) :
    evenPeriodicField k h l x = if x ∈ evenSubgroup k then h else l := by rfl

/-- At the identity `1`, `evenPeriodicField` takes the value `h`. -/
@[simp, grind =]
theorem evenPeriodicField_one (k : ℕ) (h l : ℝ) : evenPeriodicField k h l 1 = h := by
  simp [evenPeriodicField_def]

/-- `evenPeriodicField k h l` is `evenSubgroup k`-periodic. -/
theorem isNormalPeriodicField_evenPeriodicField (k : ℕ) (h l : ℝ) :
    IsNormalPeriodicField (evenSubgroup k) (evenPeriodicField k h l) := fun _ hy _ ↦ by
  simp only [evenPeriodicField_def, Subgroup.mul_mem_cancel_left (evenSubgroup k) hy]

/-- Pulling `evenPeriodicField k h l` back along `halfTreeToCayley k` yields `altField k 0 0`. -/
theorem evenPeriodicField_halfTreeToCayley (k : ℕ) (h l : ℝ) (x : HalfTree k) :
    evenPeriodicField k h l (halfTreeToCayley k x) = altField k 0 0 true h l x := by
  simp only [evenPeriodicField_def, mem_evenSubgroup_iff, wordLen_halfTreeToCayley, altField_def,
    altColor_zero_zero]
  by_cases hx : x.length % 2 = 0 <;> simp [hx]

/-- Any solution `(h, l)` of `AltSol k 0 0 lam h l` makes `evenPeriodicField k h l` satisfy
`z_x = ∏_{y ∈ S(x)} (1 + lam * z_y)⁻¹` on every non-identity vertex `x ≠ 1` of `CayleyGroup k`. -/
theorem evenPeriodicField_eq_prod_directSucc {k : ℕ} {lam h l : ℝ}
    (hsol : AltSol k 0 0 lam h l) {x : CayleyGroup k} (hx : x ≠ 1) :
    evenPeriodicField k h l x = ∏ y ∈ directSucc x, (1 + lam * evenPeriodicField k h l y)⁻¹ := by
  rcases (altSol_iff k 0 0 lam h l).1 hsol with ⟨_, _, heq_h, heq_l⟩
  rw [Nat.sub_zero, pow_zero, one_mul] at heq_h heq_l
  by_cases hxE : x ∈ evenSubgroup k
  · have hx_mod : wordLen x % 2 = 0 := mem_evenSubgroup_iff.1 hxE
    have hchild : ∀ y ∈ directSucc x, evenPeriodicField k h l y = l := fun y hy ↦ by
      have hnotE : y ∉ evenSubgroup k := by
        rw [mem_evenSubgroup_iff, (mem_directSucc.1 hy).2]; omega
      simp [evenPeriodicField_def, hnotE]
    rw [Finset.prod_congr rfl fun y hy ↦ by rw [hchild y hy], Finset.prod_const,
      card_directSucc_of_ne_one hx, ← heq_h]; simp [evenPeriodicField_def, hxE]
  · have hx_mod : wordLen x % 2 ≠ 0 := fun h0 ↦ hxE (mem_evenSubgroup_iff.2 h0)
    have hchild : ∀ y ∈ directSucc x, evenPeriodicField k h l y = h := fun y hy ↦ by
      have hyE : y ∈ evenSubgroup k := by
        rw [mem_evenSubgroup_iff, (mem_directSucc.1 hy).2]; omega
      simp [evenPeriodicField_def, hyE]
    rw [Finset.prod_congr rfl fun y hy ↦ by rw [hchild y hy], Finset.prod_const,
      card_directSucc_of_ne_one hx, ← heq_l]; simp [evenPeriodicField_def, hxE]

/-- Any solution `(h, l)` of `AltSol k 0 0 lam h l` gives a Hard-Core boundary field
`evenPeriodicField k h l ∘ halfTreeToCayley k` on `HalfTree k`. -/
theorem isBoundaryField_evenPeriodicField_halfTree {k : ℕ} {lam h l : ℝ}
    (hsol : AltSol k 0 0 lam h l) :
    IsBoundaryField k lam (evenPeriodicField k h l ∘ halfTreeToCayley k) := by
  rw [show evenPeriodicField k h l ∘ halfTreeToCayley k = altField k 0 0 true h l from
    funext (evenPeriodicField_halfTreeToCayley k h l)]
  rcases (altSol_iff k 0 0 lam h l).1 hsol with ⟨hh, hl, heq_h, heq_l⟩
  exact isBoundaryField_altField (Nat.zero_le k) (Nat.zero_le k) hh hl heq_h heq_l

/-- For `m = r = 0`, `altMeasure k 0 0 ...` is `evenSubgroup k`-periodic. -/
theorem isNormalPeriodicMeasure_altMeasure_zero_zero {k : ℕ} {lam : ℝ}
    (hlam : 0 < lam) (h l : ℝ) (hsol : AltSol k 0 0 lam h l) :
    IsNormalPeriodicMeasure (evenSubgroup k) hlam
      (altMeasure k 0 0 hlam (Nat.zero_le k) (Nat.zero_le k) h l hsol) := by
  refine ⟨evenPeriodicField k h l, isBoundaryField_evenPeriodicField_halfTree hsol,
    isNormalPeriodicField_evenPeriodicField k h l, ?_⟩
  have heq : evenPeriodicField k h l ∘ halfTreeToCayley k = altField k 0 0 true h l :=
    funext (evenPeriodicField_halfTreeToCayley k h l)
  rw [altMeasure_def]
  exact splittingGibbsMeasure_unique hlam _ fun n σ_n ↦ by
    rw [splittingGibbsMeasure_cylinder]; simp_rw [heq]

/-! ### Section 5: $H_A$-Weakly Periodic Subgroup, Operator `weakPerOp`, and $I_1, I_2$ -/

/-- Parity homomorphism `CayleyGroup k →* Multiplicative (ZMod 2)` sending generators in `A` to
`Multiplicative.ofAdd 1` and generators outside `A` to `1`. -/
def parityHomA (k : ℕ) (A : Finset (Fin (k + 1))) : CayleyGroup k →* Multiplicative (ZMod 2) :=
  CayleyGroup.lift (fun a ↦ if a ∈ A then Multiplicative.ofAdd 1 else 1)
    fun _ ↦ by split_ifs <;> rfl

/-- Definitional expansion of `parityHomA`. -/
theorem parityHomA_def (k : ℕ) (A : Finset (Fin (k + 1))) :
    parityHomA k A = CayleyGroup.lift (fun a ↦ if a ∈ A then Multiplicative.ofAdd 1 else 1)
      fun _ ↦ by split_ifs <;> rfl := by rfl

private lemma list_prod_ite_ofAdd_one {k : ℕ} (A : Finset (Fin (k + 1))) (l : List (Fin (k + 1))) :
    (l.map fun a ↦ if a ∈ A then Multiplicative.ofAdd (1 : ZMod 2) else 1).prod =
      Multiplicative.ofAdd ((∑ a ∈ A, l.count a : ℕ) : ZMod 2) := by
  induction l with
  | nil => simp
  | cons b t ih =>
    rw [List.map_cons, List.prod_cons, ih]
    have hcnt : ∀ a : Fin (k + 1), (b :: t).count a = t.count a + if a = b then 1 else 0 :=
      fun a ↦ by
        rw [List.count_cons]; by_cases hab : a = b <;> [simp [hab]; simp [hab, Ne.symm hab]]
    have hsum : (∑ a ∈ A, (b :: t).count a) = (∑ a ∈ A, t.count a) + if b ∈ A then 1 else 0 := by
      simp_rw [hcnt]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    rw [hsum, Nat.cast_add]
    by_cases hb : b ∈ A
    · simp only [hb, ↓reduceIte, Nat.cast_one, ← ofAdd_add, add_comm]
    · simp [hb]

/-- Evaluation of `parityHomA k A` via the sum of generator counts over `A`. -/
theorem parityHomA_apply {k : ℕ} (A : Finset (Fin (k + 1))) (x : CayleyGroup k) :
    parityHomA k A x = Multiplicative.ofAdd ((∑ a ∈ A, genCount a x : ℕ) : ZMod 2) := by
  simp_rw [parityHomA, CayleyGroup.lift_def, genCount_def]; exact list_prod_ite_ofAdd_one A x.1

/-- Evaluation of `parityHomA k A` on a canonical generator `gen b`. -/
@[simp, grind =]
theorem parityHomA_gen {k : ℕ} (A : Finset (Fin (k + 1))) (b : Fin (k + 1)) :
    parityHomA k A (gen b) = if b ∈ A then Multiplicative.ofAdd 1 else 1 := by simp [parityHomA]

/-- The normal subgroup $H_A \le G_k$ of words with even total generator count in `A`. -/
def subgrpA (k : ℕ) (A : Finset (Fin (k + 1))) : Subgroup (CayleyGroup k) := (parityHomA k A).ker

/-- Definitional expansion of `subgrpA`. -/
theorem subgrpA_def (k : ℕ) (A : Finset (Fin (k + 1))) : subgrpA k A = (parityHomA k A).ker := by
  rfl

/-- For every subset `A`, `subgrpA k A` is a normal subgroup of `CayleyGroup k`. -/
instance instNormalSubgrpA (k : ℕ) (A : Finset (Fin (k + 1))) : (subgrpA k A).Normal :=
  (parityHomA k A).normal_ker

/-- For every subset `A`, `subgrpA k A` has finite index in `CayleyGroup k`. -/
instance instFiniteIndexSubgrpA (k : ℕ) (A : Finset (Fin (k + 1))) : (subgrpA k A).FiniteIndex :=
  Subgroup.finiteIndex_ker (parityHomA k A)

/-- Membership in `subgrpA k A` holds iff `(∑ a ∈ A, genCount a x) % 2 = 0`. -/
@[simp, grind =]
theorem mem_subgrpA_iff {k : ℕ} {A : Finset (Fin (k + 1))} {x : CayleyGroup k} :
    x ∈ subgrpA k A ↔ (∑ a ∈ A, genCount a x) % 2 = 0 := by
  rw [subgrpA, MonoidHom.mem_ker, parityHomA_apply]
  change Multiplicative.ofAdd ((∑ a ∈ A, genCount a x : ℕ) : ZMod 2) = Multiplicative.ofAdd 0 ↔ _
  rw [Multiplicative.ofAdd.injective.eq_iff, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

/-- Computable decidability of membership in `subgrpA k A`. -/
instance instDecidableMemSubgrpA (k : ℕ) (A : Finset (Fin (k + 1))) :
    DecidablePred (· ∈ subgrpA k A) := fun _ ↦ decidable_of_iff (_ % 2 = 0) mem_subgrpA_iff.symm

/-- Right multiplication by `gen b` flips membership in `subgrpA k A` iff `b ∈ A`. -/
theorem mul_gen_mem_subgrpA_iff {k : ℕ} (A : Finset (Fin (k + 1))) (x : CayleyGroup k)
    (b : Fin (k + 1)) :
    x * gen b ∈ subgrpA k A ↔ (if b ∈ A then x ∉ subgrpA k A else x ∈ subgrpA k A) := by
  simp only [subgrpA, MonoidHom.mem_ker, map_mul, parityHomA_gen]
  by_cases hb : b ∈ A
  · simp only [hb, ↓reduceIte]
    generalize hu_eq : Multiplicative.toAdd (parityHomA k A x) = u
    have hu : parityHomA k A x = Multiplicative.ofAdd u := by rw [← hu_eq]; rfl
    rw [hu, ← ofAdd_add]
    change Multiplicative.ofAdd (u + 1) = Multiplicative.ofAdd 0 ↔
      ¬ Multiplicative.ofAdd u = Multiplicative.ofAdd 0
    rw [Multiplicative.ofAdd.injective.eq_iff, Multiplicative.ofAdd.injective.eq_iff]
    fin_cases u
    · change (0 : ZMod 2) + 1 = 0 ↔ ¬ (0 : ZMod 2) = 0; decide
    · change (1 : ZMod 2) + 1 = 0 ↔ ¬ (1 : ZMod 2) = 0; decide
  · simp [hb]

/-- Four-dimensional nonlinear operator `W` on `ℝ^4` governing $H_A$-weakly periodic Hard-Core
boundary fields for `A.card = i`. -/
noncomputable def weakPerOp (k i : ℕ) (lam : ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => (1 + lam * z 2)⁻¹ ^ i * (1 + lam * z 0)⁻¹ ^ (k - i)
  | ⟨1, _⟩ => (1 + lam * z 2)⁻¹ ^ (i - 1) * (1 + lam * z 0)⁻¹ ^ (k - i + 1)
  | ⟨2, _⟩ => (1 + lam * z 1)⁻¹ ^ (i - 1) * (1 + lam * z 3)⁻¹ ^ (k - i + 1)
  | ⟨3, _⟩ => (1 + lam * z 1)⁻¹ ^ i * (1 + lam * z 3)⁻¹ ^ (k - i)

/-- Coordinate `0` of `weakPerOp`. -/
@[simp, grind =]
theorem weakPerOp_zero (k i : ℕ) (lam : ℝ) (z : Fin 4 → ℝ) :
    weakPerOp k i lam z 0 = (1 + lam * z 2)⁻¹ ^ i * (1 + lam * z 0)⁻¹ ^ (k - i) := by rfl

/-- Coordinate `1` of `weakPerOp`. -/
@[simp, grind =]
theorem weakPerOp_one (k i : ℕ) (lam : ℝ) (z : Fin 4 → ℝ) :
    weakPerOp k i lam z 1 = (1 + lam * z 2)⁻¹ ^ (i - 1) * (1 + lam * z 0)⁻¹ ^ (k - i + 1) := by rfl

/-- Coordinate `2` of `weakPerOp`. -/
@[simp, grind =]
theorem weakPerOp_two (k i : ℕ) (lam : ℝ) (z : Fin 4 → ℝ) :
    weakPerOp k i lam z 2 = (1 + lam * z 1)⁻¹ ^ (i - 1) * (1 + lam * z 3)⁻¹ ^ (k - i + 1) := by rfl

/-- Coordinate `3` of `weakPerOp`. -/
@[simp, grind =]
theorem weakPerOp_three (k i : ℕ) (lam : ℝ) (z : Fin 4 → ℝ) :
    weakPerOp k i lam z 3 = (1 + lam * z 1)⁻¹ ^ i * (1 + lam * z 3)⁻¹ ^ (k - i) := by rfl

/-- For `1 ≤ i ≤ k`, the diagonal subspace `I₁ = {z | z 0 = z 1 ∧ z 1 = z 2 ∧ z 2 = z 3}` is
invariant under `weakPerOp k i lam`. -/
theorem weakPerOp_mem_I1 {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) (lam : ℝ) {z : Fin 4 → ℝ}
    (hz : z 0 = z 1 ∧ z 1 = z 2 ∧ z 2 = z 3) :
    weakPerOp k i lam z 0 = weakPerOp k i lam z 1 ∧
      weakPerOp k i lam z 1 = weakPerOp k i lam z 2 ∧
      weakPerOp k i lam z 2 = weakPerOp k i lam z 3 := by
  rcases hz with ⟨h01, h12, h23⟩
  have he1 : i + (k - i) = k := by omega
  have he2 : i - 1 + (k - i + 1) = k := by omega
  rw [weakPerOp_zero, weakPerOp_one, weakPerOp_two, weakPerOp_three, h01.symm,
    (h01.trans h12).symm, (h01.trans (h12.trans h23)).symm, ← pow_add, ← pow_add, he1, he2]
  exact ⟨rfl, rfl, rfl⟩

/-- The symmetric subspace `I₂ = {z | z 0 = z 3 ∧ z 1 = z 2}` is invariant under `weakPerOp`. -/
theorem weakPerOp_mem_I2 (k i : ℕ) (lam : ℝ) {z : Fin 4 → ℝ} (hz : z 0 = z 3 ∧ z 1 = z 2) :
    weakPerOp k i lam z 0 = weakPerOp k i lam z 3 ∧
      weakPerOp k i lam z 1 = weakPerOp k i lam z 2 := by
  rcases hz with ⟨h03, h12⟩
  rw [weakPerOp_zero, weakPerOp_one, weakPerOp_two, weakPerOp_three, h03, h12]; exact ⟨rfl, rfl⟩

/-- For `1 ≤ i ≤ k` and `0 < z 0`, `z ∈ I₁` is fixed by `weakPerOp k i lam` iff `TiFixedEq`. -/
theorem weakPerOp_fixed_I1_iff {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) {lam : ℝ} {z : Fin 4 → ℝ}
    (hI1 : z 0 = z 1 ∧ z 1 = z 2 ∧ z 2 = z 3) (hz0 : 0 < z 0) :
    weakPerOp k i lam z = z ↔ TiFixedEq k lam (z 0) := by
  rcases weakPerOp_mem_I1 hi1 hik lam hI1 with ⟨hw01, hw12, hw23⟩
  rcases hI1 with ⟨h01, h12, h23⟩
  have hw0 : weakPerOp k i lam z 0 = (1 + lam * z 0)⁻¹ ^ k := by
    rw [weakPerOp_zero, (h01.trans h12).symm, ← pow_add, Nat.add_sub_of_le hik]
  rw [tiFixedEq_iff]
  refine ⟨fun hfix ↦ ⟨hz0, (hw0.symm.trans (congrFun hfix 0)).symm⟩, fun ⟨_, heq⟩ ↦ ?_⟩
  have hw_eq : weakPerOp k i lam z 0 = z 0 := hw0.trans heq.symm
  ext ⟨j, hj⟩; interval_cases j <;>
    [exact hw_eq; (change weakPerOp k i lam z 1 = z 1; linarith);
     (change weakPerOp k i lam z 2 = z 2; linarith);
     (change weakPerOp k i lam z 3 = z 3; linarith)]

/-- For `1 ≤ i ≤ k` and `0 < z 0, 0 < z 1`, `z ∈ I₂` is fixed by `weakPerOp k i lam` iff
`AltSol k (k - i) (i - 1) lam (z 0) (z 1)` holds. -/
theorem weakPerOp_fixed_I2_iff {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) {lam : ℝ} {z : Fin 4 → ℝ}
    (hI2 : z 0 = z 3 ∧ z 1 = z 2) (hz0 : 0 < z 0) (hz1 : 0 < z 1) :
    weakPerOp k i lam z = z ↔ AltSol k (k - i) (i - 1) lam (z 0) (z 1) := by
  rcases weakPerOp_mem_I2 k i lam hI2 with ⟨hw03, hw12⟩
  rcases hI2 with ⟨h03, h12⟩
  have hk1 : k - (k - i) = i := by omega
  have hk2 : k - (i - 1) = k - i + 1 := by omega
  rw [altSol_iff, hk1, hk2]
  refine ⟨fun hfix ↦ ?_, fun ⟨_, _, h0, h1⟩ ↦ ?_⟩
  · have h0 := (congrFun hfix 0).symm; have h1 := (congrFun hfix 1).symm
    rw [weakPerOp_zero, h12.symm, mul_comm] at h0; rw [weakPerOp_one, h12.symm] at h1
    exact ⟨hz0, hz1, h0, h1⟩
  · have hw0 : weakPerOp k i lam z 0 = z 0 := by rw [weakPerOp_zero, h12.symm, mul_comm, ← h0]
    have hw1 : weakPerOp k i lam z 1 = z 1 := by rw [weakPerOp_one, h12.symm, ← h1]
    ext ⟨j, hj⟩; interval_cases j <;>
      [exact hw0; exact hw1; (change weakPerOp k i lam z 2 = z 2; linarith);
       (change weakPerOp k i lam z 3 = z 3; linarith)]

/-- The $H_A$-weakly periodic field on `CayleyGroup k` associated with `z : Fin 4 → ℝ`, using the
omitted root neighbor `gen 0` of `HalfTree k` at `x = 1` and `parent x` for `x ≠ 1`. -/
def weakPerFieldA (k : ℕ) (A : Finset (Fin (k + 1))) (z : Fin 4 → ℝ) (x : CayleyGroup k) : ℝ :=
  let p := if x = 1 then gen 0 else parent x
  if x ∈ subgrpA k A then (if p ∈ subgrpA k A then z 0 else z 1)
  else (if p ∈ subgrpA k A then z 2 else z 3)

/-- Unfolding equation for `weakPerFieldA`. -/
theorem weakPerFieldA_def (k : ℕ) (A : Finset (Fin (k + 1))) (z : Fin 4 → ℝ)
    (x : CayleyGroup k) : weakPerFieldA k A z x =
      let p := if x = 1 then gen 0 else parent x
      if x ∈ subgrpA k A then (if p ∈ subgrpA k A then z 0 else z 1)
      else (if p ∈ subgrpA k A then z 2 else z 3) := by rfl

/-- At the root `1`, `weakPerFieldA k A z 1` equals `z 1` if `0 ∈ A` and `z 0` otherwise. -/
@[simp, grind =]
theorem weakPerFieldA_one (k : ℕ) (A : Finset (Fin (k + 1))) (z : Fin 4 → ℝ) :
    weakPerFieldA k A z 1 = if (0 : Fin (k + 1)) ∈ A then z 1 else z 0 := by
  have hg0 : gen (0 : Fin (k + 1)) ∈ subgrpA k A ↔ (0 : Fin (k + 1)) ∉ A := by
    simpa using mul_gen_mem_subgrpA_iff A 1 0
  rw [weakPerFieldA_def]; dsimp only
  by_cases h0 : (0 : Fin (k + 1)) ∈ A <;> simp [h0, hg0]

private lemma weakPerFieldA_of_ne_one {k : ℕ} (A : Finset (Fin (k + 1))) (z : Fin 4 → ℝ)
    {x : CayleyGroup k} (hx : x ≠ 1) :
    weakPerFieldA k A z x =
      if x ∈ subgrpA k A then (if parent x ∈ subgrpA k A then z 0 else z 1)
      else (if parent x ∈ subgrpA k A then z 2 else z 3) := by
  simp [weakPerFieldA_def, hx]

/-- If all four entries of `z` are positive, then `weakPerFieldA k A z` is positive everywhere. -/
theorem weakPerFieldA_pos {k : ℕ} (A : Finset (Fin (k + 1))) {z : Fin 4 → ℝ}
    (hz : ∀ j : Fin 4, 0 < z j) (x : CayleyGroup k) : 0 < weakPerFieldA k A z x := by
  rw [weakPerFieldA_def]; dsimp only
  split_ifs <;> first | exact hz 0 | exact hz 1 | exact hz 2 | exact hz 3

/-- `weakPerFieldA k A z` is `subgrpA k A`-weakly periodic. -/
theorem isWeaklyPeriodicField_weakPerFieldA (k : ℕ) (A : Finset (Fin (k + 1))) (z : Fin 4 → ℝ) :
    IsWeaklyPeriodicField (subgrpA k A) (weakPerFieldA k A z) := by
  classical
  refine ⟨fun q₁ q₂ ↦ if q₁ = 1 then (if q₂ = 1 then z 0 else z 1)
    else (if q₂ = 1 then z 2 else z 3), fun x hx ↦ ?_⟩
  simp only [QuotientGroup.eq_one_iff, weakPerFieldA_of_ne_one A z hx]

private lemma directSucc_eq_image_erase_of_adj_parent {k : ℕ} {x : CayleyGroup k}
    {a₀ : Fin (k + 1)} (hx : x ≠ 1) (hpar : parent x = x * gen a₀) :
    directSucc x = (Finset.univ.erase a₀).image (fun b : Fin (k + 1) ↦ x * gen b) := by
  have hinj : Function.Injective (fun b : Fin (k + 1) ↦ x * gen b) :=
    fun _ _ h ↦ gen_injective k (mul_left_cancel h)
  refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
  · have hnotpar : y ≠ parent x := fun heq ↦ parent_notMem_directSucc hx (heq ▸ hy)
    rcases cayleyTreeGraph_adj.1 (mem_directSucc.1 hy).1 with ⟨b, rfl⟩
    exact Finset.mem_image.2 ⟨b, Finset.mem_erase.2
      ⟨fun hba ↦ hnotpar (hba ▸ hpar.symm), Finset.mem_univ b⟩, rfl⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ a₀),
      Finset.card_fin, Nat.add_sub_cancel, card_directSucc_of_ne_one hx]

private lemma card_erase_filter_mem {k i : ℕ} {A : Finset (Fin (k + 1))}
    (hcard : A.card = i) (hi1 : 1 ≤ i) (hik : i ≤ k) (a₀ : Fin (k + 1)) :
    ((Finset.univ.erase a₀).filter (· ∈ A)).card = (if a₀ ∈ A then i - 1 else i) ∧
      ((Finset.univ.erase a₀).filter (· ∉ A)).card =
        (if a₀ ∈ A then k - i + 1 else k - i) := by
  have hfilt : (Finset.univ.erase a₀).filter (· ∈ A) = A.erase a₀ := by ext b; simp [and_comm]
  have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase a₀) (p := (· ∈ A))
  have hscard : (Finset.univ.erase a₀).card = k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_fin, Nat.add_sub_cancel]
  rw [hfilt, hscard] at htot; rw [hfilt]
  by_cases ha : a₀ ∈ A
  · have hc1 : (A.erase a₀).card = i - 1 := by rw [Finset.card_erase_of_mem ha, hcard]
    have hc2 : ((Finset.univ.erase a₀).filter (fun x ↦ x ∉ A)).card = k - i + 1 := by omega
    simp only [ha, ↓reduceIte, hc1, hc2, and_self]
  · have hc1 : (A.erase a₀).card = i := (Finset.erase_eq_of_notMem ha).symm ▸ hcard
    have hc2 : ((Finset.univ.erase a₀).filter (fun x ↦ x ∉ A)).card = k - i := by omega
    simp only [ha, ↓reduceIte, hc1, hc2, and_self]

private lemma prod_erase_ite_mem {k i : ℕ} {A : Finset (Fin (k + 1))}
    (hcard : A.card = i) (hi1 : 1 ≤ i) (hik : i ≤ k) (a₀ : Fin (k + 1)) (u v : ℝ) :
    (∏ b ∈ Finset.univ.erase a₀, if b ∈ A then u else v) =
      if a₀ ∈ A then u ^ (i - 1) * v ^ (k - i + 1) else u ^ i * v ^ (k - i) := by
  obtain ⟨hc1, hc2⟩ := card_erase_filter_mem hcard hi1 hik a₀
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hc1, hc2]
  by_cases ha : a₀ ∈ A <;> simp [ha]

private lemma parent_mul_gen_eq_of_mem_erase {k : ℕ} {x : CayleyGroup k} {a₀ : Fin (k + 1)}
    (hx : x ≠ 1) (hpar : parent x = x * gen a₀) {b : Fin (k + 1)}
    (hb : b ∈ Finset.univ.erase a₀) : parent (x * gen b) = x := by
  have hy_ds : x * gen b ∈ directSucc x :=
    directSucc_eq_image_erase_of_adj_parent hx hpar ▸ Finset.mem_image_of_mem _ hb
  have hlen := (mem_directSucc.1 hy_ds).2
  exact (parent_unique (cayleyTreeGraph_adj.2 ⟨b, rfl⟩).symm fun hbad ↦ by
    have := (mem_directSucc.1 hbad).2; omega).symm

/-- Any fixed point `z` of `weakPerOp k i lam` with `A.card = i` (`1 ≤ i ≤ k`) gives an
$H_A$-weakly periodic field `weakPerFieldA k A z` satisfying
`z_x = ∏_{y ∈ S(x)} (1 + lam * z_y)⁻¹` on every non-root vertex `x ≠ 1`. -/
theorem weakPerFieldA_eq_prod_directSucc {k i : ℕ} {A : Finset (Fin (k + 1))} {lam : ℝ}
    {z : Fin 4 → ℝ} (hcard : A.card = i) (hi1 : 1 ≤ i) (hik : i ≤ k)
    (hfix : weakPerOp k i lam z = z) {x : CayleyGroup k} (hx : x ≠ 1) :
    weakPerFieldA k A z x = ∏ y ∈ directSucc x, (1 + lam * weakPerFieldA k A z y)⁻¹ := by
  obtain ⟨a₀, hpar⟩ := cayleyTreeGraph_adj.1 (adj_parent_of_ne_one hx)
  rw [directSucc_eq_image_erase_of_adj_parent hx hpar,
    Finset.prod_image (fun _ _ _ _ h ↦ gen_injective k (mul_left_cancel h))]
  have hpar_mem : parent x ∈ subgrpA k A ↔
      (if a₀ ∈ A then x ∉ subgrpA k A else x ∈ subgrpA k A) := by
    rw [hpar, mul_gen_mem_subgrpA_iff]
  have hne1 : ∀ b ∈ Finset.univ.erase a₀, x * gen b ≠ 1 := fun b hb h1 ↦
    hx (by simpa [h1] using (parent_mul_gen_eq_of_mem_erase hx hpar hb).symm)
  by_cases hxA : x ∈ subgrpA k A
  · have hterm : ∀ b ∈ Finset.univ.erase a₀,
        (1 + lam * weakPerFieldA k A z (x * gen b))⁻¹ =
          if b ∈ A then (1 + lam * z 2)⁻¹ else (1 + lam * z 0)⁻¹ := fun b hb ↦ by
      simp only [weakPerFieldA_of_ne_one A z (hne1 b hb),
        parent_mul_gen_eq_of_mem_erase hx hpar hb, hxA, ↓reduceIte, mul_gen_mem_subgrpA_iff]
      by_cases hbA : b ∈ A <;> simp [hbA]
    rw [Finset.prod_congr rfl hterm, prod_erase_ite_mem hcard hi1 hik]
    by_cases haA : a₀ ∈ A
    · have hpA : parent x ∉ subgrpA k A := by simpa [haA, hxA] using hpar_mem
      simp only [weakPerFieldA_of_ne_one A z hx, hxA, hpA, haA, ↓reduceIte]
      rw [← weakPerOp_one, hfix]
    · have hpA : parent x ∈ subgrpA k A := hpar_mem.2 (by simp [haA, hxA])
      simp only [weakPerFieldA_of_ne_one A z hx, hxA, hpA, haA, ↓reduceIte]
      rw [← weakPerOp_zero, hfix]
  · have hterm : ∀ b ∈ Finset.univ.erase a₀,
        (1 + lam * weakPerFieldA k A z (x * gen b))⁻¹ =
          if b ∈ A then (1 + lam * z 1)⁻¹ else (1 + lam * z 3)⁻¹ := fun b hb ↦ by
      simp only [weakPerFieldA_of_ne_one A z (hne1 b hb),
        parent_mul_gen_eq_of_mem_erase hx hpar hb, hxA, ↓reduceIte, mul_gen_mem_subgrpA_iff]
      by_cases hbA : b ∈ A <;> simp [hbA]
    rw [Finset.prod_congr rfl hterm, prod_erase_ite_mem hcard hi1 hik]
    by_cases haA : a₀ ∈ A
    · have hpA : parent x ∈ subgrpA k A := hpar_mem.2 (by simp [haA, hxA])
      simp only [weakPerFieldA_of_ne_one A z hx, hxA, hpA, haA, ↓reduceIte]
      rw [← weakPerOp_two, hfix]
    · have hpA : parent x ∉ subgrpA k A := fun hp ↦ hxA (by simpa [haA] using hpar_mem.1 hp)
      simp only [weakPerFieldA_of_ne_one A z hx, hxA, hpA, haA, ↓reduceIte]
      rw [← weakPerOp_three, hfix]

private lemma parent_gen {k : ℕ} (b : Fin (k + 1)) : parent (gen b) = 1 := CayleyGroup.ext rfl

private lemma halfTreeToCayley_singleton {k : ℕ} (j : Fin k) :
    halfTreeToCayley k [j] = gen ((0 : Fin (k + 1)).succAbove j) := by
  change (1 : CayleyGroup k) * gen ((0 : Fin (k + 1)).succAbove j) = _; rw [one_mul]

private lemma image_succAbove_zero {k : ℕ} :
    (Finset.univ.image (Fin.succAbove (0 : Fin (k + 1)))) = Finset.univ.erase 0 := by
  ext b; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
  exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ ⟨Fin.succAbove_ne 0 j, trivial⟩,
    fun hb ↦ Fin.exists_succAbove_eq hb.1⟩

private lemma mem_subgrpA_iff_mem_of_mul_gen {k : ℕ} (A : Finset (Fin (k + 1)))
    (u v : CayleyGroup k) (a₀ : Fin (k + 1)) (hv : v = u * gen a₀) :
    (v ∈ subgrpA k A ↔ u ∈ subgrpA k A) ↔ a₀ ∉ A := by
  rw [hv, mul_gen_mem_subgrpA_iff]
  by_cases ha : a₀ ∈ A
  · simp only [ha, ↓reduceIte, not_true_eq_false, iff_false]; tauto
  · simp [ha]

private lemma halfTreeToCayley_ne_one_of_ne_nil {k : ℕ} {x : HalfTree k} (hx : x ≠ []) :
    halfTreeToCayley k x ≠ 1 := fun h1 ↦ hx <| by
  have hlen : (halfTreeToCayley k x).1.length = 0 := by simp [h1]
  rwa [← wordLen_def, wordLen_halfTreeToCayley, List.length_eq_zero_iff] at hlen

private lemma image_halfSucc_eq_image_erase {k : ℕ} (x : HalfTree k) :
    ∃ (u : CayleyGroup k) (a₀ : Fin (k + 1)),
      (x = [] → u = 1 ∧ a₀ = 0) ∧ (x ≠ [] → u = halfTreeToCayley k x ∧ parent u = u * gen a₀) ∧
        (∀ b ∈ Finset.univ.erase a₀, u * gen b ≠ 1 ∧ parent (u * gen b) = u) ∧
        (halfSucc x).image (halfTreeToCayley k) =
          (Finset.univ.erase a₀).image (fun b : Fin (k + 1) ↦ u * gen b) := by
  by_cases hx : x = []
  · subst hx
    refine ⟨1, 0, fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ absurd rfl h, fun b _ ↦ ?_, ?_⟩
    · rw [one_mul]; exact ⟨gen_ne_one b, parent_gen b⟩
    · ext w; simp only [Finset.mem_image, mem_halfSucc, ← image_succAbove_zero, one_mul]
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨_, ⟨j, Finset.mem_univ j, rfl⟩, (halfTreeToCayley_singleton j).symm⟩
      · rintro ⟨_, ⟨j, _, rfl⟩, rfl⟩
        exact ⟨[j], ⟨j, rfl⟩, halfTreeToCayley_singleton j⟩
  · have hu := halfTreeToCayley_ne_one_of_ne_nil hx
    obtain ⟨a₀, hpar⟩ := cayleyTreeGraph_adj.1 (adj_parent_of_ne_one hu)
    refine ⟨halfTreeToCayley k x, a₀, fun h ↦ absurd h hx, fun _ ↦ ⟨rfl, hpar⟩,
      fun b hb ↦ ⟨fun h1 ↦ hu (by
        simpa [h1] using (parent_mul_gen_eq_of_mem_erase hu hpar hb).symm),
        parent_mul_gen_eq_of_mem_erase hu hpar hb⟩, ?_⟩
    rw [image_halfSucc_halfTreeToCayley k hx, directSucc_eq_image_erase_of_adj_parent hu hpar]

/-- When `A.card = i` (`1 ≤ i ≤ k`), `z` has positive entries, and `z` is a fixed point of
`weakPerOp k i lam`, `weakPerFieldA k A z ∘ halfTreeToCayley k` satisfies
`IsBoundaryField k lam`. -/
theorem isBoundaryField_weakPerFieldA_halfTree {k i : ℕ} {A : Finset (Fin (k + 1))}
    {lam : ℝ} {z : Fin 4 → ℝ} (hcard : A.card = i) (hi1 : 1 ≤ i) (hik : i ≤ k)
    (hz_pos : ∀ j : Fin 4, 0 < z j) (hfix : weakPerOp k i lam z = z) :
    IsBoundaryField k lam (weakPerFieldA k A z ∘ halfTreeToCayley k) := by
  rw [isBoundaryField_iff]
  refine ⟨fun x ↦ weakPerFieldA_pos A hz_pos (halfTreeToCayley k x), fun x ↦ ?_⟩
  by_cases hx : x = []
  · subst hx
    simp only [Function.comp_apply, halfTreeToCayley_nil, weakPerFieldA_one,
      prod_halfSucc_eq_fin, halfTreeToCayley_singleton]
    have hsucc : (∏ j : Fin k, (1 + lam * weakPerFieldA k A z
        (gen ((0 : Fin (k + 1)).succAbove j)))⁻¹) =
        ∏ b ∈ Finset.univ.erase 0, (1 + lam * weakPerFieldA k A z (gen b))⁻¹ := by
      rw [← image_succAbove_zero,
        Finset.prod_image (fun _ _ _ _ hab ↦ Fin.succAbove_right_injective hab)]
    have hterm : ∀ b ∈ Finset.univ.erase (0 : Fin (k + 1)),
        (1 + lam * weakPerFieldA k A z (gen b))⁻¹ =
          if b ∈ A then (1 + lam * z 2)⁻¹ else (1 + lam * z 0)⁻¹ := fun b _ ↦ by
      have hg : gen b ∈ subgrpA k A ↔ b ∉ A := by
        simpa only [Subgroup.one_mem, iff_true] using
          mem_subgrpA_iff_mem_of_mul_gen A 1 (gen b) b (one_mul _).symm
      rw [weakPerFieldA_of_ne_one A z (gen_ne_one b), parent_gen]
      by_cases hb : b ∈ A
      · simp [hb, show gen b ∉ subgrpA k A from fun hm ↦ hg.1 hm hb]
      · simp [hb, hg.2 hb]
    rw [hsucc, Finset.prod_congr rfl hterm, prod_erase_ite_mem hcard hi1 hik]
    by_cases h0 : (0 : Fin (k + 1)) ∈ A
    · simp only [h0, ↓reduceIte]; rw [← weakPerOp_one, hfix]
    · simp only [h0, ↓reduceIte]; rw [← weakPerOp_zero, hfix]
  · rw [Function.comp_apply, weakPerFieldA_eq_prod_directSucc hcard hi1 hik hfix
      (halfTreeToCayley_ne_one_of_ne_nil hx), ← image_halfSucc_halfTreeToCayley k hx,
      Finset.prod_image (fun _ _ _ _ hab ↦ (halfTreeToCayley k).injective hab)]
    rfl

/-- Under the hypotheses of `isBoundaryField_weakPerFieldA_halfTree`, the induced Splitting Gibbs
Measure is `subgrpA k A`-weakly periodic. -/
theorem isWeaklyPeriodicMeasure_weakPerFieldA {k i : ℕ} {A : Finset (Fin (k + 1))}
    {lam : ℝ} {z : Fin 4 → ℝ} (hlam : 0 < lam) (hcard : A.card = i) (hi1 : 1 ≤ i)
    (hik : i ≤ k) (hz_pos : ∀ j : Fin 4, 0 < z j) (hfix : weakPerOp k i lam z = z) :
    IsWeaklyPeriodicMeasure (subgrpA k A) hlam
      (splittingGibbsMeasure k lam (weakPerFieldA k A z ∘ halfTreeToCayley k) hlam
        (isBoundaryField_weakPerFieldA_halfTree hcard hi1 hik hz_pos hfix)) :=
  ⟨weakPerFieldA k A z, isBoundaryField_weakPerFieldA_halfTree hcard hi1 hik hz_pos hfix,
    isWeaklyPeriodicField_weakPerFieldA k A z, rfl⟩

private lemma weakPerFieldA_eq_ite_of_I2 {k : ℕ} (A : Finset (Fin (k + 1))) {z : Fin 4 → ℝ}
    (hI2 : z 0 = z 3 ∧ z 1 = z 2) {u : CayleyGroup k} (hu1 : u ≠ 1) :
    weakPerFieldA k A z u =
      if (u ∈ subgrpA k A ↔ parent u ∈ subgrpA k A) then z 0 else z 1 := by
  rw [weakPerFieldA_of_ne_one A z hu1]
  by_cases hu : u ∈ subgrpA k A <;> by_cases hp : parent u ∈ subgrpA k A <;>
    simp [hu, hp, hI2.1, hI2.2]

/-- On `I₂ = {z | z 0 = z 3 ∧ z 1 = z 2}`, when `z 0 ≠ z 1`, `A.card = i`, and `1 ≤ i ≤ k`, at
every `x : HalfTree k` the child counts in `halfSucc x` with values `z 0` and `z 1` match
`(m, k - m) = (k - i, i)` when `weakPerFieldA ... = z 0` and `(k - r, r) = (k - i + 1, i - 1)` when
`weakPerFieldA ... = z 1`. -/
theorem weakPerFieldA_halfTree_child_counts {k i : ℕ} {A : Finset (Fin (k + 1))}
    {z : Fin 4 → ℝ} (hI2 : z 0 = z 3 ∧ z 1 = z 2) (hne : z 0 ≠ z 1)
    (hcard : A.card = i) (hi1 : 1 ≤ i) (hik : i ≤ k) (x : HalfTree k) :
    (weakPerFieldA k A z (halfTreeToCayley k x) = z 0 →
      ((halfSucc x).filter fun y ↦
          weakPerFieldA k A z (halfTreeToCayley k y) = z 0).card = k - i ∧
        ((halfSucc x).filter fun y ↦
          weakPerFieldA k A z (halfTreeToCayley k y) = z 1).card = i) ∧
    (weakPerFieldA k A z (halfTreeToCayley k x) = z 1 →
      ((halfSucc x).filter fun y ↦
          weakPerFieldA k A z (halfTreeToCayley k y) = z 0).card = k - i + 1 ∧
        ((halfSucc x).filter fun y ↦
          weakPerFieldA k A z (halfTreeToCayley k y) = z 1).card = i - 1) := by
  obtain ⟨u, a₀, hnil, hnonnil, hchild_par, himg⟩ := image_halfSucc_eq_image_erase x
  have hu_eq : halfTreeToCayley k x = u := by
    by_cases hx : x = []
    · subst hx; simp [(hnil rfl).1]
    · exact (hnonnil hx).1.symm
  have hu_val : weakPerFieldA k A z u = if a₀ ∉ A then z 0 else z 1 := by
    by_cases hx : x = []
    · rcases hnil hx with ⟨rfl, rfl⟩
      by_cases h0 : (0 : Fin (k + 1)) ∈ A <;> simp [h0]
    · have hu1 : u ≠ 1 := (hnonnil hx).1 ▸ halfTreeToCayley_ne_one_of_ne_nil hx
      have hpiff : (u ∈ subgrpA k A ↔ parent u ∈ subgrpA k A) ↔ a₀ ∉ A :=
        (iff_comm (a := u ∈ subgrpA k A)).trans
          (mem_subgrpA_iff_mem_of_mul_gen A u (parent u) a₀ (hnonnil hx).2)
      rw [weakPerFieldA_eq_ite_of_I2 A hI2 hu1]
      by_cases ha : a₀ ∈ A
      · simp only [ha, not_true_eq_false, ↓reduceIte,
          show ¬ (u ∈ subgrpA k A ↔ parent u ∈ subgrpA k A) from fun h ↦ hpiff.1 h ha]
      · simp only [ha, not_false_eq_true, ↓reduceIte, hpiff.2 ha]
  have hcard_z : ∀ target : ℝ,
      ((halfSucc x).filter fun y ↦ weakPerFieldA k A z (halfTreeToCayley k y) = target).card =
        ((Finset.univ.erase a₀).filter fun b ↦ weakPerFieldA k A z (u * gen b) = target).card := by
    intro target
    have hfi : ((halfSucc x).filter fun y ↦
          weakPerFieldA k A z (halfTreeToCayley k y) = target).image (halfTreeToCayley k) =
        ((Finset.univ.erase a₀).filter fun b ↦
          weakPerFieldA k A z (u * gen b) = target).image (fun b ↦ u * gen b) := by
      ext w; simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨y, ⟨hy_s, hy_v⟩, rfl⟩
        rcases Finset.mem_image.1 (himg ▸ Finset.mem_image_of_mem _ hy_s) with ⟨b, hb, hwb⟩
        exact ⟨b, ⟨hb, hwb.symm ▸ hy_v⟩, hwb⟩
      · rintro ⟨b, ⟨hb, hb_v⟩, rfl⟩
        rcases Finset.mem_image.1 (himg.symm ▸ Finset.mem_image_of_mem _ hb) with ⟨y, hy_s, hwy⟩
        exact ⟨y, ⟨hy_s, hwy.symm ▸ hb_v⟩, hwy⟩
    rw [← Finset.card_image_of_injective ((halfSucc x).filter _) (halfTreeToCayley k).injective,
      hfi, Finset.card_image_of_injective ((Finset.univ.erase a₀).filter _)
        (fun _ _ h ↦ gen_injective k (mul_left_cancel h))]
  have hchild_val : ∀ b ∈ Finset.univ.erase a₀,
      weakPerFieldA k A z (u * gen b) = if b ∉ A then z 0 else z 1 := fun b hb ↦ by
    have hciff : (u * gen b ∈ subgrpA k A ↔ parent (u * gen b) ∈ subgrpA k A) ↔ b ∉ A := by
      rw [(hchild_par b hb).2]; exact mem_subgrpA_iff_mem_of_mul_gen A u (u * gen b) b rfl
    rw [weakPerFieldA_eq_ite_of_I2 A hI2 (hchild_par b hb).1]
    by_cases hbA : b ∈ A
    · simp only [hbA, not_true_eq_false, ↓reduceIte,
        show ¬ (u * gen b ∈ subgrpA k A ↔ parent (u * gen b) ∈ subgrpA k A) from
          fun h ↦ hciff.1 h hbA]
    · simp only [hbA, not_false_eq_true, ↓reduceIte, hciff.2 hbA]
  have hfilt0 : ((Finset.univ.erase a₀).filter fun b ↦ weakPerFieldA k A z (u * gen b) = z 0) =
      (Finset.univ.erase a₀).filter (· ∉ A) :=
    Finset.filter_congr fun b hb ↦ by
      rw [hchild_val b hb]; by_cases hbA : b ∈ A <;> simp [hbA, hne.symm]
  have hfilt1 : ((Finset.univ.erase a₀).filter fun b ↦ weakPerFieldA k A z (u * gen b) = z 1) =
      (Finset.univ.erase a₀).filter (· ∈ A) :=
    Finset.filter_congr fun b hb ↦ by
      rw [hchild_val b hb]; by_cases hbA : b ∈ A <;> simp [hbA, hne]
  obtain ⟨hc1, hc2⟩ := card_erase_filter_mem hcard hi1 hik a₀
  rw [hu_eq, hcard_z (z 0), hcard_z (z 1), hfilt0, hfilt1, hu_val]
  refine ⟨fun hux ↦ ?_, fun hux ↦ ?_⟩
  · have ha0 : a₀ ∉ A := by by_contra ha; simp [ha, hne.symm] at hux
    simp only [ha0, ↓reduceIte] at hc1 hc2; exact ⟨hc2, hc1⟩
  · have ha0 : a₀ ∈ A := by by_contra ha; simp [ha, hne] at hux
    simp only [ha0, ↓reduceIte] at hc1 hc2; exact ⟨hc2, hc1⟩

/-- On `I₁`, any positive fixed point of `weakPerOp k i lam` induces `tiGibbsMeasure k hlam`. -/
theorem weakPerMeasure_eq_tiGibbsMeasure_of_mem_I1 {k i : ℕ} {A : Finset (Fin (k + 1))}
    {lam : ℝ} {z : Fin 4 → ℝ} (hlam : 0 < lam) (hcard : A.card = i) (hi1 : 1 ≤ i)
    (hik : i ≤ k) (hz_pos : ∀ j : Fin 4, 0 < z j)
    (hI1 : z 0 = z 1 ∧ z 1 = z 2 ∧ z 2 = z 3) (hfix : weakPerOp k i lam z = z) :
    splittingGibbsMeasure k lam (weakPerFieldA k A z ∘ halfTreeToCayley k) hlam
        (isBoundaryField_weakPerFieldA_halfTree hcard hi1 hik hz_pos hfix) =
      tiGibbsMeasure k hlam := by
  have hz0 := tiSol_unique hlam ((weakPerOp_fixed_I1_iff hi1 hik hI1 (hz_pos 0)).mp hfix)
  rcases hI1 with ⟨h01, h12, h23⟩
  have hconst : weakPerFieldA k A z ∘ halfTreeToCayley k = fun _ ↦ tiSol k lam := funext fun x ↦ by
    simp only [Function.comp_apply, weakPerFieldA_def]; split_ifs <;> linarith
  rw [tiGibbsMeasure_def]; exact splittingGibbsMeasure_unique hlam _ fun n σ_n ↦ by
    rw [splittingGibbsMeasure_cylinder]; simp_rw [hconst]

/-- On `I₂ = {z | z 0 = z 3 ∧ z 1 = z 2}`, any positive solution of `AltSol k (k - i) (i - 1)`
gives a `subgrpA k A`-weakly periodic Splitting Gibbs Measure. -/
theorem isWeaklyPeriodicMeasure_weakPerFieldA_of_I2 {k i : ℕ} {A : Finset (Fin (k + 1))}
    {lam : ℝ} {z : Fin 4 → ℝ} (hlam : 0 < lam) (hcard : A.card = i) (hi1 : 1 ≤ i)
    (hik : i ≤ k) (hz_pos : ∀ j : Fin 4, 0 < z j)
    (hI2 : z 0 = z 3 ∧ z 1 = z 2) (hsol : AltSol k (k - i) (i - 1) lam (z 0) (z 1)) :
    IsWeaklyPeriodicMeasure (subgrpA k A) hlam
      (splittingGibbsMeasure k lam (weakPerFieldA k A z ∘ halfTreeToCayley k) hlam
        (isBoundaryField_weakPerFieldA_halfTree hcard hi1 hik hz_pos
          ((weakPerOp_fixed_I2_iff hi1 hik hI2 (hz_pos 0) (hz_pos 1)).mpr hsol))) :=
  isWeaklyPeriodicMeasure_weakPerFieldA hlam hcard hi1 hik hz_pos
    ((weakPerOp_fixed_I2_iff hi1 hik hI2 (hz_pos 0) (hz_pos 1)).mpr hsol)

end Papers.arxiv_2306_03429
