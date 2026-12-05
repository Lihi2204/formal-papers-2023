module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Lesage-Landry, Julien Pallage,
   "Online Dynamic Submodular Optimization", arXiv:2306.10835 (v3),
   https://arxiv.org/abs/2306.10835.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.LovaszSubgradient
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Finset.SymmDiff

/-!
# Preliminaries for Online Dynamic Submodular Optimization

This module formalizes Section 2 of *Online Dynamic Submodular Optimization*
(`arXiv:2306.10835v3` by Antoine Lesage-Landry and Julien Pallage):

* **Dynamic $\alpha$-regret (`dynamicAlphaRegret`, `dynamicRegret`)**: benchmarked against the
  round-optimal comparators `Sstar t` over horizon `T`.
* **Cumulative round-optimum variation (`pathVariation`, `cardPathVariation`)**:
  symmetric-difference variation `V_T = ∑_{t=2}^T √(card (Sstar t ∆ Sstar (t - 1)))`, its
  Euclidean indicator norm identity `pathVariation_eq_sum_norm_indicatorVec`, and cardinality
  variation `∑_{t=2}^T card (Sstar t ∆ Sstar (t - 1)) ≤ √n · V_T`.
* **Characteristic vectors and feasible convex hull (`indicatorVec`)**: `{0, 1}`-indicator
  embeddings in `EuclideanSpace ℝ V`, Euclidean distance `‖χ_A - χ_B‖ = √(card (A ∆ B))`,
  coordinate bounds `[0, 1]^V`, norm bound `‖x‖ ≤ √n`, compactness, and completeness of
  `convexHull ℝ (indicatorVec '' Sset)`.
* **Diminishing marginal returns (`IsDiminishingReturns`)**: repaired diminishing marginal
  returns property (`i ∉ B`) and its equivalence `isDiminishingReturns_iff_isSubmodular` with
  `TauCeti.IsSubmodular`.
* **Sublinearity / Hannan consistency (`IsSublinear`)**: vanishing time-averaged regret
  `g T / T → 0` as `T → ∞`, together with general helper lemmas for `O(1 + V_T)` and
  `O(√T (1 + V_T))` regret bounds.

## Main declarations

* `symmDiffCard`, `symmDiffCard_def`, `symmDiffCard_self`, `symmDiffCard_comm`,
  `symmDiffCard_le_card`, `symmDiffCard_le_sqrt_mul_sqrt`.
* `dynamicAlphaRegret`, `dynamicAlphaRegret_def`, `dynamicRegret`, `dynamicRegret_def`,
  `dynamicAlphaRegret_one`, `dynamicRegret_eq_sum`, `dynamicAlphaRegret_zero`,
  `dynamicAlphaRegret_succ`.
* `pathVariation`, `pathVariation_def`, `pathVariation_zero`, `pathVariation_one`,
  `pathVariation_succ`, `pathVariation_nonneg`, `pathVariation_eq_sum_norm_indicatorVec`,
  `cardPathVariation`, `cardPathVariation_def`, `cardPathVariation_succ`,
  `cardPathVariation_nonneg`, `cardPathVariation_le_sqrt_card_mul_pathVariation`.
* `indicatorVec`, `indicatorVec_def`, `indicatorVec_apply`,
  `norm_indicatorVec_sub_indicatorVec`, `mem_Icc_of_mem_convexHull_indicatorVec`,
  `norm_le_sqrt_card_of_mem_Icc`, `norm_le_sqrt_card_of_mem_convexHull_indicatorVec`,
  `subset_closedBall_and_isCompact_convexHull_indicatorVec`.
* `IsDiminishingReturns`, `isDiminishingReturns_def`, `isDiminishingReturns_iff_isSubmodular`.
* `IsSublinear`, `isSublinear_def`, `isSublinear_of_le_const_add_mul`,
  `isSublinear_of_le_sqrt_mul`.

## Source correspondence

* Section 2.1 (`Online optimization`, Definition 2.1, Eq. (1)): `dynamicAlphaRegret`,
  `dynamicRegret`, `pathVariation`, `pathVariation_eq_sum_norm_indicatorVec`, `indicatorVec`,
  `norm_indicatorVec_sub_indicatorVec`.
* Section 2.2 (`Submodularity`, Eq. (2)): `IsDiminishingReturns`,
  `isDiminishingReturns_iff_isSubmodular`, plus `lovaszExtension`, `Optimization.lovaszSubgradient`,
  and `Optimization.thresholdSet` from `PaperLib.Optimization.Combinatorial.LovaszSubgradient`.

## Formalization notes

* Section 2.2 omits the disjointness hypothesis `i ∉ B` in the diminishing marginal returns
  inequality; `IsDiminishingReturns` includes `i ∉ B` (counterexample to the unguarded statement
  is formalized in `Papers.arxiv_2306_10835.Errata`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2306_10835

open Optimization

/-! ### Symmetric-difference cardinality -/

section SymmDiffCard

variable {V : Type*} [DecidableEq V]

/-- Cardinality `card (A ∆ B)` of the symmetric difference of two finite subsets of `V`. -/
def symmDiffCard (A B : Finset V) : ℕ :=
  (symmDiff A B).card

/-- Definitional formula for `symmDiffCard`. -/
theorem symmDiffCard_def (A B : Finset V) : symmDiffCard A B = (symmDiff A B).card :=
  rfl

/-- Symmetric-difference cardinality of a set with itself is zero. -/
@[simp]
theorem symmDiffCard_self (A : Finset V) : symmDiffCard A A = 0 := by
  simp [symmDiffCard]

/-- Symmetry of `symmDiffCard`. -/
theorem symmDiffCard_comm (A B : Finset V) : symmDiffCard A B = symmDiffCard B A := by
  rw [symmDiffCard, symmDiff_comm, symmDiffCard]

/-- On a finite ground type `V`, `symmDiffCard A B ≤ Fintype.card V`. -/
theorem symmDiffCard_le_card [Fintype V] (A B : Finset V) :
    symmDiffCard A B ≤ Fintype.card V :=
  Finset.card_le_univ (symmDiff A B)

/-- Upper bound `card (A ∆ B) ≤ √(card V) · √(card (A ∆ B))` in `ℝ`. -/
theorem symmDiffCard_le_sqrt_mul_sqrt [Fintype V] (A B : Finset V) :
    (symmDiffCard A B : ℝ) ≤
      Real.sqrt (Fintype.card V : ℝ) * Real.sqrt (symmDiffCard A B : ℝ) := by
  set k : ℕ := symmDiffCard A B
  set n : ℕ := Fintype.card V
  have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (symmDiffCard_le_card A B)
  have hsq : (k : ℝ) ^ 2 ≤ (Real.sqrt (n : ℝ) * Real.sqrt (k : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (Nat.cast_nonneg k)]
    nlinarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
  have hrhs_nonneg : 0 ≤ Real.sqrt (n : ℝ) * Real.sqrt (k : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]

end SymmDiffCard

/-! ### Dynamic $\alpha$-regret and round-optimum path variation -/

section RegretAndVariation

variable {V : Type*}

/-- Dynamic `α`-regret `R_α^d(T) = ∑_{t=1}^T (f_t(S_t) - α f_t(S_t^⋆))` over horizon `T`. -/
def dynamicAlphaRegret (T : ℕ) (α : ℝ) (f : Fin T → Finset V → ℝ)
    (S Sstar : Fin T → Finset V) : ℝ :=
  ∑ t : Fin T, (f t (S t) - α * f t (Sstar t))

/-- Definitional formula for `dynamicAlphaRegret`. -/
theorem dynamicAlphaRegret_def (T : ℕ) (α : ℝ) (f : Fin T → Finset V → ℝ)
    (S Sstar : Fin T → Finset V) :
    dynamicAlphaRegret T α f S Sstar = ∑ t : Fin T, (f t (S t) - α * f t (Sstar t)) :=
  rfl

/-- Standard dynamic (`1`-)regret `R^d(T) = ∑_{t=1}^T (f_t(S_t) - f_t(S_t^⋆))`. -/
def dynamicRegret (T : ℕ) (f : Fin T → Finset V → ℝ) (S Sstar : Fin T → Finset V) : ℝ :=
  dynamicAlphaRegret T 1 f S Sstar

/-- Definitional formula for `dynamicRegret`. -/
theorem dynamicRegret_def (T : ℕ) (f : Fin T → Finset V → ℝ) (S Sstar : Fin T → Finset V) :
    dynamicRegret T f S Sstar = dynamicAlphaRegret T 1 f S Sstar :=
  rfl

/-- Dynamic `1`-regret coincides with `dynamicRegret`. -/
@[simp]
theorem dynamicAlphaRegret_one (T : ℕ) (f : Fin T → Finset V → ℝ)
    (S Sstar : Fin T → Finset V) :
    dynamicAlphaRegret T 1 f S Sstar = dynamicRegret T f S Sstar :=
  rfl

/-- Sum formula for `dynamicRegret`. -/
theorem dynamicRegret_eq_sum (T : ℕ) (f : Fin T → Finset V → ℝ) (S Sstar : Fin T → Finset V) :
    dynamicRegret T f S Sstar = ∑ t : Fin T, (f t (S t) - f t (Sstar t)) := by
  simp [dynamicRegret, dynamicAlphaRegret]

/-- Over a zero-round horizon, dynamic `α`-regret vanishes. -/
@[simp]
theorem dynamicAlphaRegret_zero (α : ℝ) (f : Fin 0 → Finset V → ℝ)
    (S Sstar : Fin 0 → Finset V) :
    dynamicAlphaRegret 0 α f S Sstar = 0 := by
  simp [dynamicAlphaRegret]

/-- Splitting round `1` (`0 : Fin (T + 1)`) from rounds `2..T+1` in `dynamicAlphaRegret`. -/
theorem dynamicAlphaRegret_succ (T : ℕ) (α : ℝ) (f : Fin (T + 1) → Finset V → ℝ)
    (S Sstar : Fin (T + 1) → Finset V) :
    dynamicAlphaRegret (T + 1) α f S Sstar =
      (f 0 (S 0) - α * f 0 (Sstar 0)) +
        ∑ t : Fin T, (f t.succ (S t.succ) - α * f t.succ (Sstar t.succ)) := by
  rw [dynamicAlphaRegret_def, Fin.sum_univ_succ]

/-- Cumulative round-optimum variation `V_T = ∑_{t=2}^T √(card (S_t^⋆ ∆ S_{t-1}^⋆))`. -/
noncomputable def pathVariation [DecidableEq V] (T : ℕ) (Sstar : Fin T → Finset V) : ℝ :=
  ∑ t : Fin (T - 1),
    Real.sqrt (symmDiffCard (Sstar ⟨t.1 + 1, by omega⟩) (Sstar ⟨t.1, by omega⟩) : ℝ)

/-- Definitional formula for `pathVariation`. -/
theorem pathVariation_def [DecidableEq V] (T : ℕ) (Sstar : Fin T → Finset V) :
    pathVariation T Sstar =
      ∑ t : Fin (T - 1),
        Real.sqrt (symmDiffCard (Sstar ⟨t.1 + 1, by omega⟩) (Sstar ⟨t.1, by omega⟩) : ℝ) :=
  rfl

/-- Path variation over `0` rounds is `0`. -/
@[simp]
theorem pathVariation_zero [DecidableEq V] (Sstar : Fin 0 → Finset V) :
    pathVariation 0 Sstar = 0 := by
  simp [pathVariation]

/-- Path variation over `1` round is `0`. -/
theorem pathVariation_one [DecidableEq V] (Sstar : Fin 1 → Finset V) :
    pathVariation 1 Sstar = 0 := by
  simp [pathVariation]

/-- Explicit successor-horizon formula for `pathVariation`. -/
@[simp]
theorem pathVariation_succ [DecidableEq V] (T : ℕ) (Sstar : Fin (T + 1) → Finset V) :
    pathVariation (T + 1) Sstar =
      ∑ t : Fin T, Real.sqrt (symmDiffCard (Sstar t.succ) (Sstar t.castSucc) : ℝ) :=
  rfl

/-- Nonnegativity of `pathVariation`. -/
theorem pathVariation_nonneg [DecidableEq V] (T : ℕ) (Sstar : Fin T → Finset V) :
    0 ≤ pathVariation T Sstar :=
  Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

/-- Cumulative symmetric-difference cardinality variation `∑_{t=2}^T card (S_t^⋆ ∆ S_{t-1}^⋆)`. -/
def cardPathVariation [DecidableEq V] (T : ℕ) (Sstar : Fin T → Finset V) : ℝ :=
  ∑ t : Fin (T - 1),
    (symmDiffCard (Sstar ⟨t.1 + 1, by omega⟩) (Sstar ⟨t.1, by omega⟩) : ℝ)

/-- Definitional formula for `cardPathVariation`. -/
theorem cardPathVariation_def [DecidableEq V] (T : ℕ) (Sstar : Fin T → Finset V) :
    cardPathVariation T Sstar =
      ∑ t : Fin (T - 1),
        (symmDiffCard (Sstar ⟨t.1 + 1, by omega⟩) (Sstar ⟨t.1, by omega⟩) : ℝ) :=
  rfl

/-- Explicit successor-horizon formula for `cardPathVariation`. -/
@[simp]
theorem cardPathVariation_succ [DecidableEq V] (T : ℕ) (Sstar : Fin (T + 1) → Finset V) :
    cardPathVariation (T + 1) Sstar =
      ∑ t : Fin T, (symmDiffCard (Sstar t.succ) (Sstar t.castSucc) : ℝ) :=
  rfl

/-- Nonnegativity of `cardPathVariation`. -/
theorem cardPathVariation_nonneg [DecidableEq V] (T : ℕ) (Sstar : Fin T → Finset V) :
    0 ≤ cardPathVariation T Sstar :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- Comparison between symmetric-difference cardinality variation and Euclidean path variation:
`cardPathVariation T Sstar ≤ √(card V) · pathVariation T Sstar`. -/
theorem cardPathVariation_le_sqrt_card_mul_pathVariation [Fintype V] [DecidableEq V]
    (T : ℕ) (Sstar : Fin T → Finset V) :
    cardPathVariation T Sstar ≤ Real.sqrt (Fintype.card V : ℝ) * pathVariation T Sstar := by
  rw [cardPathVariation_def, pathVariation_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ ↦ symmDiffCard_le_sqrt_mul_sqrt _ _

end RegretAndVariation

/-! ### Characteristic vectors and convex hull of feasible subsets -/

section IndicatorAndConvexHull

variable {V : Type*} [DecidableEq V]

/-- Characteristic vector `χ_S ∈ {0, 1}^V` embedded in `EuclideanSpace ℝ V`. -/
def indicatorVec (S : Finset V) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (fun e ↦ if e ∈ S then (1 : ℝ) else 0)

/-- Definitional formula for `indicatorVec`. -/
theorem indicatorVec_def (S : Finset V) :
    indicatorVec S = WithLp.toLp 2 (fun e ↦ if e ∈ S then (1 : ℝ) else 0) :=
  rfl

/-- Coordinate evaluation of `indicatorVec`. -/
@[simp]
theorem indicatorVec_apply (S : Finset V) (e : V) :
    indicatorVec S e = if e ∈ S then (1 : ℝ) else 0 :=
  rfl

/-- Euclidean distance between characteristic vectors equals `√(card (A ∆ B))`. -/
theorem norm_indicatorVec_sub_indicatorVec [Fintype V] (A B : Finset V) :
    ‖indicatorVec A - indicatorVec B‖ = Real.sqrt (symmDiffCard A B : ℝ) := by
  have hsq : ‖indicatorVec A - indicatorVec B‖ ^ 2 = (symmDiffCard A B : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm :
        ∀ e : V, ‖(indicatorVec A - indicatorVec B) e‖ ^ 2 =
          if e ∈ symmDiff A B then (1 : ℝ) else 0 := by
      intro e
      simp only [PiLp.sub_apply, indicatorVec_apply, Real.norm_eq_abs, sq_abs, Finset.mem_symmDiff]
      by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;> simp [ha, hb]
    simp_rw [hterm, Finset.sum_boole, symmDiffCard, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  rw [← Real.sqrt_sq (norm_nonneg (indicatorVec A - indicatorVec B)), hsq]

/-- Euclidean path-variation identity `V_T = ∑_{t=2}^T ‖χ_{S_t^⋆} - χ_{S_{t-1}^⋆}‖`. -/
theorem pathVariation_eq_sum_norm_indicatorVec [Fintype V] (T : ℕ) (Sstar : Fin T → Finset V) :
    pathVariation T Sstar =
      ∑ t : Fin (T - 1),
        ‖indicatorVec (Sstar ⟨t.1 + 1, by omega⟩) - indicatorVec (Sstar ⟨t.1, by omega⟩)‖ := by
  rw [pathVariation_def]
  exact Finset.sum_congr rfl fun t _ ↦ (norm_indicatorVec_sub_indicatorVec _ _).symm

/-- Every point in `convexHull ℝ (indicatorVec '' Sset)` lies coordinatewise in `[0, 1]`. -/
theorem mem_Icc_of_mem_convexHull_indicatorVec {Sset : Set (Finset V)}
    {x : EuclideanSpace ℝ V} (hx : x ∈ convexHull ℝ (indicatorVec '' Sset)) (e : V) :
    0 ≤ x e ∧ x e ≤ 1 := by
  let box : Set (EuclideanSpace ℝ V) := {y | ∀ i : V, y i ∈ Set.Icc (0 : ℝ) 1}
  have hconv : Convex ℝ box := by
    intro y hy z hz a b ha hb hab i
    exact (convex_Icc (0 : ℝ) 1) (hy i) (hz i) ha hb hab
  have hsub : indicatorVec '' Sset ⊆ box := by
    rintro _ ⟨S, _, rfl⟩ i
    by_cases hi : i ∈ S <;> simp [hi]
  exact convexHull_min hsub hconv hx e

omit [DecidableEq V] in
/-- Any vector in `[0, 1]^V` has Euclidean norm at most `√(card V)`. -/
theorem norm_le_sqrt_card_of_mem_Icc [Fintype V] {x : EuclideanSpace ℝ V}
    (hx : ∀ e : V, 0 ≤ x e ∧ x e ≤ 1) :
    ‖x‖ ≤ Real.sqrt (Fintype.card V : ℝ) := by
  have hsq : ‖x‖ ^ 2 ≤ (Fintype.card V : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ e : V, ‖x e‖ ^ 2 ≤ ∑ _e : V, (1 : ℝ) := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith [(hx e).1, (hx e).2]
      _ = (Fintype.card V : ℝ) := by simp
  rw [← Real.sqrt_sq (norm_nonneg x)]
  exact Real.sqrt_le_sqrt hsq

/-- Any vector in `convexHull ℝ (indicatorVec '' Sset)` has Euclidean norm at most `√(card V)`. -/
theorem norm_le_sqrt_card_of_mem_convexHull_indicatorVec [Fintype V] {Sset : Set (Finset V)}
    {x : EuclideanSpace ℝ V} (hx : x ∈ convexHull ℝ (indicatorVec '' Sset)) :
    ‖x‖ ≤ Real.sqrt (Fintype.card V : ℝ) :=
  norm_le_sqrt_card_of_mem_Icc (mem_Icc_of_mem_convexHull_indicatorVec hx)

/-- `convexHull ℝ (indicatorVec '' Sset)` lies in the closed ball of radius `√(card V)` and is
compact in `EuclideanSpace ℝ V`. -/
theorem subset_closedBall_and_isCompact_convexHull_indicatorVec [Fintype V]
    (Sset : Set (Finset V)) :
    convexHull ℝ (indicatorVec '' Sset) ⊆ Metric.closedBall 0 (Real.sqrt (Fintype.card V : ℝ)) ∧
      IsCompact (convexHull ℝ (indicatorVec '' Sset)) := by
  refine ⟨fun x hx ↦ ?_, (Sset.toFinite.image indicatorVec).isCompact_convexHull ℝ⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_sqrt_card_of_mem_convexHull_indicatorVec hx

end IndicatorAndConvexHull

/-! ### Diminishing marginal returns and submodularity equivalence -/

section DiminishingReturns

variable {V : Type*} [DecidableEq V]

/-- Repaired diminishing marginal returns property: for all `A ⊆ B` and `i ∈ V \ B`,
`f (insert i A) - f A ≥ f (insert i B) - f B`. -/
def IsDiminishingReturns (f : Finset V → ℝ) : Prop :=
  ∀ ⦃A B : Finset V⦄ ⦃i : V⦄, A ⊆ B → i ∉ B → f (insert i A) - f A ≥ f (insert i B) - f B

/-- Definitional characterization of `IsDiminishingReturns`. -/
theorem isDiminishingReturns_def (f : Finset V → ℝ) :
    IsDiminishingReturns f ↔
      ∀ ⦃A B : Finset V⦄ ⦃i : V⦄, A ⊆ B → i ∉ B → f (insert i B) - f B ≤ f (insert i A) - f A :=
  Iff.rfl

/-- `IsDiminishingReturns f` is equivalent to `TauCeti.IsSubmodular f`. -/
theorem isDiminishingReturns_iff_isSubmodular (f : Finset V → ℝ) :
    IsDiminishingReturns f ↔ TauCeti.IsSubmodular f := by
  rw [isDiminishingReturns_def, isSubmodular_iff_marginalReturn_antitone]
  simp only [marginalReturn_def]
  exact ⟨fun h S T hST e he ↦ h hST he, fun h A B i hAB hi ↦ h hAB hi⟩

end DiminishingReturns

/-! ### Sublinearity (Hannan consistency) -/

section Sublinearity

/-- A bound `g : ℕ → ℝ` is sublinear (`o(T)`, Hannan-consistent) if `g T / T → 0` as `T → ∞`. -/
def IsSublinear (g : ℕ → ℝ) : Prop :=
  Filter.Tendsto (fun T : ℕ ↦ g T / (T : ℝ)) Filter.atTop (nhds 0)

/-- Definitional characterization of `IsSublinear`. -/
theorem isSublinear_def (g : ℕ → ℝ) :
    IsSublinear g ↔ Filter.Tendsto (fun T : ℕ ↦ g T / (T : ℝ)) Filter.atTop (nhds 0) :=
  Iff.rfl

private lemma tendsto_const_div_nat_atTop (c : ℝ) :
    Filter.Tendsto (fun T : ℕ ↦ c / (T : ℝ)) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private lemma tendsto_sqrt_nat_div_nat_atTop :
    Filter.Tendsto (fun T : ℕ ↦ Real.sqrt (T : ℝ) / (T : ℝ)) Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun T : ℕ ↦ (1 : ℝ) / Real.sqrt (T : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil (b ^ 2), fun n hn ↦
        Real.le_sqrt_of_sq_le (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn))⟩)
  refine h0.congr' (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩)
  have hTp : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsq : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hTp).ne'
  rw [one_div, eq_div_iff hTp.ne', inv_mul_eq_div, div_eq_iff hsq, Real.mul_self_sqrt hTp.le]

/-- Any sequence `0 ≤ g T ≤ C + c * v T` (for `T ≥ 1`) with `IsSublinear v` is sublinear. -/
theorem isSublinear_of_le_const_add_mul {g v : ℕ → ℝ} (C c : ℝ)
    (hg0 : ∀ T : ℕ, 1 ≤ T → 0 ≤ g T) (hgv : ∀ T : ℕ, 1 ≤ T → g T ≤ C + c * v T)
    (hv : IsSublinear v) :
    IsSublinear g := by
  have hlim : Filter.Tendsto (fun T : ℕ ↦ C / (T : ℝ) + c * (v T / (T : ℝ)))
      Filter.atTop (nhds (0 + c * 0)) :=
    (tendsto_const_div_nat_atTop C).add (tendsto_const_nhds.mul hv)
  rw [mul_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦
      div_nonneg (hg0 T hT) (Nat.cast_nonneg T)⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩)
  have hTp : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  calc
    g T / (T : ℝ) ≤ (C + c * v T) / (T : ℝ) := div_le_div_of_nonneg_right (hgv T hT) hTp.le
    _ = C / (T : ℝ) + c * (v T / (T : ℝ)) := by ring

/-- Any sequence `0 ≤ g T ≤ (a * v T + b) * √T` (for `T ≥ 1`) where `v T / √T → 0` is
sublinear. -/
theorem isSublinear_of_le_sqrt_mul {g v : ℕ → ℝ} (a b : ℝ)
    (hg0 : ∀ T : ℕ, 1 ≤ T → 0 ≤ g T)
    (hgv : ∀ T : ℕ, 1 ≤ T → g T ≤ (a * v T + b) * Real.sqrt (T : ℝ))
    (hv : Filter.Tendsto (fun T : ℕ ↦ v T / Real.sqrt (T : ℝ)) Filter.atTop (nhds 0)) :
    IsSublinear g := by
  have hlim :
      Filter.Tendsto
        (fun T : ℕ ↦ a * (v T / Real.sqrt (T : ℝ)) + b * (Real.sqrt (T : ℝ) / (T : ℝ)))
        Filter.atTop (nhds (a * 0 + b * 0)) :=
    (tendsto_const_nhds.mul hv).add (tendsto_const_nhds.mul tendsto_sqrt_nat_div_nat_atTop)
  rw [mul_zero, mul_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦
      div_nonneg (hg0 T hT) (Nat.cast_nonneg T)⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩)
  have hTp : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsq_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTp
  have hbound : g T / (T : ℝ) ≤ (a * v T + b) * Real.sqrt (T : ℝ) / (T : ℝ) :=
    div_le_div_of_nonneg_right (hgv T hT) hTp.le
  have heq :
      (a * v T + b) * Real.sqrt (T : ℝ) / (T : ℝ) =
        a * (v T / Real.sqrt (T : ℝ)) + b * (Real.sqrt (T : ℝ) / (T : ℝ)) := by
    have hsq_sq : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) :=
      Real.mul_self_sqrt hTp.le
    calc
      (a * v T + b) * Real.sqrt (T : ℝ) / (T : ℝ)
          = a * (v T * Real.sqrt (T : ℝ) / (T : ℝ)) + b * (Real.sqrt (T : ℝ) / (T : ℝ)) := by
            ring
      _ = a * (v T / Real.sqrt (T : ℝ)) + b * (Real.sqrt (T : ℝ) / (T : ℝ)) := by
            congr 2
            rw [div_eq_div_iff hTp.ne' hsq_pos.ne', mul_assoc, hsq_sq]
  exact hbound.trans_eq heq

end Sublinearity

end Papers.arxiv_2306_10835

end
