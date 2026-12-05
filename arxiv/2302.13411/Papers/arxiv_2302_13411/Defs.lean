module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena,
   and Kitti Varga, "Newton-type algorithms for inverse optimization I: weighted bottleneck Hamming
   distance and $\ell_\infty$-norm objectives", arXiv:2302.13411 (v1),
   https://arxiv.org/abs/2302.13411v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Inverse Combinatorial Optimization Foundations

Core mathematical definitions and basic API lemmas for constrained minimum-cost inverse
combinatorial optimization problems on a finite ground set `S`, under both the weighted bottleneck
Hamming distance objective and the weighted $\ell_\infty$-norm objective, for single and multiple
cost functions.

Lower and upper box bounds are modeled canonically as `ℓ : S → WithBot ℝ` and `u : S → WithTop ℝ`,
matching $\ell \colon S \to \mathbb{R} \cup \{-\infty\}$ and
$u \colon S \to \mathbb{R} \cup \{+\infty\}$ without impossible $+\infty$ lower bounds or
$-\infty$ upper bounds.

## Main declarations

- `Papers.arxiv_2302_13411.withBotVal`, `Papers.arxiv_2302_13411.withTopVal`: finite-value
  projections from `WithBot ℝ` and `WithTop ℝ` to `ℝ` (defaulting to `0` at `⊥` and `⊤`).
- `Papers.arxiv_2302_13411.AlgoRun`: bundled output `(result, oracleCalls)` of a Newton-type
  oracle algorithm.
- `Papers.arxiv_2302_13411.le_one_of_inv_eq_nat`: weights `w(s) > 0` with integral reciprocals
  satisfy `w(s) ≤ 1`.
- `Papers.arxiv_2302_13411.setCost`: linear cost $\sum_{s \in X} c(s)$ of a finite subset
  `X : Finset S`.
- `Papers.arxiv_2302_13411.invWeightSum`: reciprocal weight sum
  $\frac{1}{w}(X) = \sum_{s \in X} \frac{1}{w(s)}$.
- `Papers.arxiv_2302_13411.invWeightNorm`: ground-set reciprocal weight norm
  $\|w\|_{-1} = \frac{1}{w}(S)$.
- `Papers.arxiv_2302_13411.BoundsOrdered`: coordinatewise bound consistency $\ell(s) \le u(s)$.
- `Papers.arxiv_2302_13411.IsWithinBounds`: lower and upper box constraints
  $\ell(s) \le p(s) \le u(s)$.
- `Papers.arxiv_2302_13411.IsMinCostSolution`: optimality of `F* ∈ ℱ` with respect to a cost
  function `c'`.
- `Papers.arxiv_2302_13411.IsFeasibleDeviation`,
  `Papers.arxiv_2302_13411.IsMultiFeasibleDeviation`: feasibility of a deviation vector
  `p : S → ℝ` for single and multiple cost functions.
- `Papers.arxiv_2302_13411.bottleneckHamming`: weighted bottleneck Hamming distance
  $\mathrm{H}_{\infty, w}(p) = \max(\{0\} \cup \{w(s) \mid p(s) \ne 0\})$, with
  `Papers.arxiv_2302_13411.bottleneckHamming_le_bottleneckHamming_iff` characterizing its induced
  order under positive weights.
- `Papers.arxiv_2302_13411.weightedLInfNorm`: weighted $\ell_\infty$-norm
  $\|p\|_{\infty, w} = \max(\{0\} \cup \{w(s) \cdot |p(s)| \mid s \in S\})$, with
  `Papers.arxiv_2302_13411.weightedLInfNorm_eq_sup'` confirming agreement with
  $\max_{s \in S} w(s)|p(s)|$ on nonempty `S` under nonnegative weights.
- `Papers.arxiv_2302_13411.IsBottleneckOptimal`,
  `Papers.arxiv_2302_13411.IsMultiBottleneckOptimal`, `Papers.arxiv_2302_13411.IsLInfOptimal`,
  `Papers.arxiv_2302_13411.IsMultiLInfOptimal`: optimality predicates for both objectives in the
  single-cost and multi-cost settings.
- `Papers.arxiv_2302_13411.IsMinCostOracle`: specification of a black-box optimization oracle
  $\mathcal{O}$ returning a minimum-cost member of `ℱ` for any cost function `c' : S → ℝ`.

## Source correspondence

- `main_part_1.tex` (Section 1, "Problem definitions",
  lines 137–158): ground set, symmetric difference, $w(X)$, $\frac{1}{w}(X)$, $\|w\|_{-1}$,
  feasibility conditions `(a)`, `(a')`, `(b)`, objective functions `(c)`, `(c')`, and oracle
  $\mathcal{O}$.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators symmDiff

namespace Papers.arxiv_2302_13411

section Basic

variable {S : Type*}

/-- Extract the finite real value of `x : WithBot ℝ`, defaulting to `0` at `⊥`. -/
def withBotVal (x : WithBot ℝ) : ℝ :=
  match x with
  | ⊥ => 0
  | (a : ℝ) => a

/-- Definitional formula for `withBotVal`. -/
theorem withBotVal_def (x : WithBot ℝ) :
    withBotVal x = match x with | ⊥ => 0 | (a : ℝ) => a := rfl

@[simp, grind =] theorem withBotVal_bot : withBotVal (⊥ : WithBot ℝ) = 0 := rfl

@[simp, grind =] theorem withBotVal_coe (a : ℝ) : withBotVal (a : WithBot ℝ) = a := rfl

/-- Extract the finite real value of `x : WithTop ℝ`, defaulting to `0` at `⊤`. -/
def withTopVal (x : WithTop ℝ) : ℝ :=
  match x with
  | ⊤ => 0
  | (b : ℝ) => b

/-- Definitional formula for `withTopVal`. -/
theorem withTopVal_def (x : WithTop ℝ) :
    withTopVal x = match x with | ⊤ => 0 | (b : ℝ) => b := rfl

@[simp, grind =] theorem withTopVal_top : withTopVal (⊤ : WithTop ℝ) = 0 := rfl

@[simp, grind =] theorem withTopVal_coe (b : ℝ) : withTopVal (b : WithTop ℝ) = b := rfl

/-- Output of an oracle-based inverse optimization algorithm: either an optimal threshold together
with a deviation vector, or `none` indicating infeasibility, paired with the exact number of
oracle calls made. -/
@[ext] structure AlgoRun (S : Type*) where
  /-- Returned optimal threshold and deviation vector, or `none` if infeasible. -/
  result : Option (ℝ × (S → ℝ))
  /-- Exact number of calls made to the optimization oracle. -/
  oracleCalls : ℕ

/-- A positive weight whose reciprocal is a natural number is at most `1`. -/
theorem le_one_of_inv_eq_nat {w : S → ℝ} {invW : S → ℕ} {s : S}
    (hw : 0 < w s) (hinv : (w s)⁻¹ = (invW s : ℝ)) : w s ≤ 1 := by
  have hpos : (0 : ℝ) < (invW s : ℝ) := hinv ▸ inv_pos.mpr hw
  have h1 : (1 : ℝ) ≤ (invW s : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (by
      intro h0
      rw [h0, Nat.cast_zero] at hpos
      exact lt_irrefl 0 hpos))
  have h1' : (1 : ℝ) ≤ (w s)⁻¹ := hinv.symm ▸ h1
  have hmul := mul_le_mul_of_nonneg_left h1' hw.le
  rw [mul_one, mul_inv_cancel₀ hw.ne'] at hmul
  exact hmul

/-- Linear cost `c(X) = ∑ s ∈ X, c s` of a subset `X` of the ground set. -/
def setCost (c : S → ℝ) (X : Finset S) : ℝ :=
  ∑ s ∈ X, c s

/-- Definitional formula for `setCost`. -/
theorem setCost_def (c : S → ℝ) (X : Finset S) : setCost c X = ∑ s ∈ X, c s := rfl

@[simp, grind =] theorem setCost_empty (c : S → ℝ) : setCost c ∅ = 0 := by
  simp [setCost_def]

@[simp, grind =] theorem setCost_sub (c p : S → ℝ) (X : Finset S) :
    setCost (c - p) X = setCost c X - setCost p X := by
  simp [setCost_def, Finset.sum_sub_distrib]

@[simp, grind =] theorem setCost_add (c p : S → ℝ) (X : Finset S) :
    setCost (c + p) X = setCost c X + setCost p X := by
  simp [setCost_def, Finset.sum_add_distrib]

/-- Cost difference between two subsets rewritten over their set differences. -/
theorem setCost_sub_setCost [DecidableEq S] (c : S → ℝ) (X Y : Finset S) :
    setCost c X - setCost c Y = setCost c (X \ Y) - setCost c (Y \ X) := by
  simp only [setCost_def]
  have hX : ∑ s ∈ X, c s = ∑ s ∈ X \ Y, c s + ∑ s ∈ X ∩ Y, c s := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter X Y), Finset.sdiff_union_inter]
  have hY : ∑ s ∈ Y, c s = ∑ s ∈ Y \ X, c s + ∑ s ∈ X ∩ Y, c s := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter Y X),
      Finset.sdiff_union_inter]
  linarith

/-- Modified-cost difference `(c - p)(X) - (c - p)(Y)` expanded via `X \ Y` and `Y \ X`. -/
theorem setCost_sub_diff [DecidableEq S] (c p : S → ℝ) (X Y : Finset S) :
    setCost (c - p) X - setCost (c - p) Y =
      setCost c X - setCost c Y - setCost p (X \ Y) + setCost p (Y \ X) := by
  rw [setCost_sub, setCost_sub]
  have hp := setCost_sub_setCost p X Y
  linarith

/-- Reciprocal weight sum `(1/w)(X) = ∑ s ∈ X, (w s)⁻¹`. -/
noncomputable def invWeightSum (w : S → ℝ) (X : Finset S) : ℝ :=
  ∑ s ∈ X, (w s)⁻¹

/-- Definitional formula for `invWeightSum`. -/
theorem invWeightSum_def (w : S → ℝ) (X : Finset S) :
    invWeightSum w X = ∑ s ∈ X, (w s)⁻¹ := rfl

@[simp, grind =] theorem invWeightSum_empty (w : S → ℝ) : invWeightSum w ∅ = 0 := by
  simp [invWeightSum_def]

/-- Nonnegativity of `invWeightSum` for positive weights. -/
theorem invWeightSum_nonneg {w : S → ℝ} (hw : ∀ s, 0 < w s) (X : Finset S) :
    0 ≤ invWeightSum w X := by
  rw [invWeightSum_def]
  exact Finset.sum_nonneg fun s _ ↦ inv_nonneg.mpr (hw s).le

/-- Strict positivity of `invWeightSum` on a nonempty subset for positive weights. -/
theorem invWeightSum_pos {w : S → ℝ} (hw : ∀ s, 0 < w s) {X : Finset S} (hX : X.Nonempty) :
    0 < invWeightSum w X := by
  rw [invWeightSum_def]
  exact Finset.sum_pos (fun s _ ↦ inv_pos.mpr (hw s)) hX

/-- Monotonicity of `invWeightSum` for positive weights. -/
theorem invWeightSum_mono {w : S → ℝ} (hw : ∀ s, 0 < w s) {X Y : Finset S} (hXY : X ⊆ Y) :
    invWeightSum w X ≤ invWeightSum w Y := by
  rw [invWeightSum_def, invWeightSum_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg hXY fun s _ _ ↦ inv_nonneg.mpr (hw s).le

/-- Additivity of `invWeightSum` on disjoint subsets. -/
theorem invWeightSum_union_of_disjoint [DecidableEq S] (w : S → ℝ) {X Y : Finset S}
    (h : Disjoint X Y) :
    invWeightSum w (X ∪ Y) = invWeightSum w X + invWeightSum w Y := by
  simp only [invWeightSum_def, Finset.sum_union h]

/-- Decomposition of `invWeightSum` over a symmetric difference. -/
theorem invWeightSum_symmDiff [DecidableEq S] (w : S → ℝ) (X Y : Finset S) :
    invWeightSum w (X ∆ Y) = invWeightSum w (X \ Y) + invWeightSum w (Y \ X) := by
  rw [Finset.symmDiff_def]
  exact invWeightSum_union_of_disjoint w disjoint_sdiff_sdiff

/-- The ground-set reciprocal weight norm `‖w‖₋₁ = (1/w)(S)`. -/
noncomputable def invWeightNorm [Fintype S] (w : S → ℝ) : ℝ :=
  invWeightSum w Finset.univ

/-- Definitional formula for `invWeightNorm`. -/
theorem invWeightNorm_def [Fintype S] (w : S → ℝ) :
    invWeightNorm w = invWeightSum w Finset.univ := rfl

/-- Nonnegativity of `invWeightNorm` for positive weights. -/
theorem invWeightNorm_nonneg [Fintype S] {w : S → ℝ} (hw : ∀ s, 0 < w s) :
    0 ≤ invWeightNorm w :=
  invWeightSum_nonneg hw Finset.univ

/-- Every subset's reciprocal weight sum is bounded above by `‖w‖₋₁`. -/
theorem invWeightSum_le_invWeightNorm [Fintype S] {w : S → ℝ} (hw : ∀ s, 0 < w s)
    (X : Finset S) :
    invWeightSum w X ≤ invWeightNorm w :=
  invWeightSum_mono hw (Finset.subset_univ X)

/-- Coordinatewise ordering `ℓ ≤ u` between lower bounds `ℓ : S → WithBot ℝ` and upper bounds
`u : S → WithTop ℝ`: whenever `ℓ s = a` is finite, `(a : WithTop ℝ) ≤ u s`. -/
def BoundsOrdered (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) : Prop :=
  ∀ s, ∀ a : ℝ, ℓ s = (a : WithBot ℝ) → (a : WithTop ℝ) ≤ u s

/-- Unfolding characterization of `BoundsOrdered`. -/
@[simp, grind =] theorem boundsOrdered_iff {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} :
    BoundsOrdered ℓ u ↔ ∀ s, ∀ a : ℝ, ℓ s = (a : WithBot ℝ) → (a : WithTop ℝ) ≤ u s :=
  Iff.rfl

/-- Box-constraint predicate `ℓ(s) ≤ p(s) ≤ u(s)` for all `s : S`, where `ℓ : S → WithBot ℝ`
and `u : S → WithTop ℝ`. -/
def IsWithinBounds (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (p : S → ℝ) : Prop :=
  ∀ s, ℓ s ≤ (p s : WithBot ℝ) ∧ (p s : WithTop ℝ) ≤ u s

/-- Unfolding characterization of `IsWithinBounds`. -/
@[simp, grind =] theorem isWithinBounds_iff {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ}
    {p : S → ℝ} :
    IsWithinBounds ℓ u p ↔ ∀ s, ℓ s ≤ (p s : WithBot ℝ) ∧ (p s : WithTop ℝ) ≤ u s := Iff.rfl

/-- Every deviation vector satisfies the unconstrained bounds `(⊥, ⊤)`. -/
theorem isWithinBounds_bot_top (p : S → ℝ) :
    IsWithinBounds (fun _ : S ↦ (⊥ : WithBot ℝ)) (fun _ : S ↦ (⊤ : WithTop ℝ)) p :=
  fun _ ↦ ⟨bot_le, le_top⟩

/-- The unconstrained bounds `(⊥, ⊤)` are ordered. -/
theorem boundsOrdered_bot_top :
    BoundsOrdered (fun _ : S ↦ (⊥ : WithBot ℝ)) (fun _ : S ↦ (⊤ : WithTop ℝ)) :=
  fun _ _ h ↦ (WithBot.bot_ne_coe h).elim

/-- `BoundsOrdered ℓ u` holds if and only if there exists a deviation vector within `[ℓ, u]`. -/
theorem boundsOrdered_iff_exists_isWithinBounds {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} :
    BoundsOrdered ℓ u ↔ ∃ p : S → ℝ, IsWithinBounds ℓ u p := by
  constructor
  · intro hord
    refine ⟨fun s ↦ match ℓ s with
      | (a : ℝ) => a
      | ⊥ => match u s with
        | (b : ℝ) => b
        | ⊤ => 0, fun s ↦ ?_⟩
    cases hℓ : ℓ s with
    | bot =>
      cases hu : u s with
      | top => simp [hℓ, hu]
      | coe b => simp [hℓ, hu]
    | coe a =>
      simp only [hℓ, le_refl, true_and]
      exact hord s a hℓ
  · rintro ⟨p, hp⟩ s a ha
    have h1 : a ≤ p s := WithBot.coe_le_coe.mp (ha ▸ (hp s).1)
    exact le_trans (WithTop.coe_le_coe.mpr h1) (hp s).2

/-- `F*` is a minimum-cost member of `ℱ` with respect to `c'`. -/
def IsMinCostSolution (ℱ : Finset (Finset S)) (F_star : Finset S) (c' : S → ℝ) : Prop :=
  F_star ∈ ℱ ∧ ∀ F ∈ ℱ, setCost c' F_star ≤ setCost c' F

/-- Unfolding characterization of `IsMinCostSolution`. -/
@[simp, grind =] theorem isMinCostSolution_iff {ℱ : Finset (Finset S)} {F_star : Finset S}
    {c' : S → ℝ} :
    IsMinCostSolution ℱ F_star c' ↔ F_star ∈ ℱ ∧ ∀ F ∈ ℱ, setCost c' F_star ≤ setCost c' F :=
  Iff.rfl

/-- `p` is a feasible deviation vector for the constrained inverse optimization problem
`(S, ℱ, F*, c, ℓ, u)`: `F*` is minimum-cost under `c - p`, and `ℓ ≤ p ≤ u`. -/
def IsFeasibleDeviation (ℱ : Finset (Finset S)) (F_star : Finset S) (c : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (p : S → ℝ) : Prop :=
  IsMinCostSolution ℱ F_star (c - p) ∧ IsWithinBounds ℓ u p

/-- Unfolding characterization of `IsFeasibleDeviation`. -/
@[simp, grind =] theorem isFeasibleDeviation_iff {ℱ : Finset (Finset S)} {F_star : Finset S}
    {c : S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {p : S → ℝ} :
    IsFeasibleDeviation ℱ F_star c ℓ u p ↔
      IsMinCostSolution ℱ F_star (c - p) ∧ IsWithinBounds ℓ u p :=
  Iff.rfl

/-- `p` is a feasible deviation vector for the multiple-cost constrained inverse optimization
problem `(S, ℱ, F*, {cʲ}_{j ∈ ι}, ℓ, u)`. -/
def IsMultiFeasibleDeviation {ι : Type*} (ℱ : Finset (Finset S)) (F_star : Finset S)
    (cs : ι → S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (p : S → ℝ) : Prop :=
  (∀ j, IsMinCostSolution ℱ F_star (cs j - p)) ∧ IsWithinBounds ℓ u p

/-- Unfolding characterization of `IsMultiFeasibleDeviation`. -/
@[simp, grind =] theorem isMultiFeasibleDeviation_iff {ι : Type*} {ℱ : Finset (Finset S)}
    {F_star : Finset S} {cs : ι → S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {p : S → ℝ} :
    IsMultiFeasibleDeviation ℱ F_star cs ℓ u p ↔
      (∀ j, IsMinCostSolution ℱ F_star (cs j - p)) ∧ IsWithinBounds ℓ u p :=
  Iff.rfl

/-- Multi-cost feasibility is equivalent to single-cost feasibility for every `j` when `ι` is
nonempty. -/
theorem isMultiFeasibleDeviation_iff_forall {ι : Type*} [Nonempty ι] {ℱ : Finset (Finset S)}
    {F_star : Finset S} {cs : ι → S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {p : S → ℝ} :
    IsMultiFeasibleDeviation ℱ F_star cs ℓ u p ↔
      ∀ j, IsFeasibleDeviation ℱ F_star (cs j) ℓ u p := by
  constructor
  · intro ⟨hmin, hbd⟩ j
    exact ⟨hmin j, hbd⟩
  · intro h
    obtain ⟨j₀⟩ := ‹Nonempty ι›
    exact ⟨fun j ↦ (h j).1, (h j₀).2⟩

/-- Specification of an optimization oracle `𝒪` returning a minimum-cost member of `ℱ` for any
cost function `c' : S → ℝ`. -/
def IsMinCostOracle (ℱ : Finset (Finset S)) (𝒪 : (S → ℝ) → Finset S) : Prop :=
  ∀ c' : S → ℝ, IsMinCostSolution ℱ (𝒪 c') c'

/-- Unfolding characterization of `IsMinCostOracle`. -/
@[simp, grind =] theorem isMinCostOracle_iff {ℱ : Finset (Finset S)}
    {𝒪 : (S → ℝ) → Finset S} :
    IsMinCostOracle ℱ 𝒪 ↔ ∀ c' : S → ℝ, IsMinCostSolution ℱ (𝒪 c') c' :=
  Iff.rfl

/-- On any nonempty finite family `ℱ`, a minimum-cost oracle exists. -/
theorem exists_isMinCostOracle {ℱ : Finset (Finset S)} (hℱ : ℱ.Nonempty) :
    ∃ 𝒪 : (S → ℝ) → Finset S, IsMinCostOracle ℱ 𝒪 := by
  classical
  have h : ∀ c' : S → ℝ, ∃ F, IsMinCostSolution ℱ F c' := fun c' ↦ by
    obtain ⟨F, hF, hmin⟩ := Finset.exists_min_image ℱ (setCost c') hℱ
    exact ⟨F, hF, hmin⟩
  exact ⟨fun c' ↦ (h c').choose, fun c' ↦ (h c').choose_spec⟩

/-- `F*` is minimum-cost under `c'` iff `c'(F*) ≤ c'(𝒪 c')` for a minimum-cost oracle `𝒪`. -/
theorem isMinCostSolution_iff_le_oracle {ℱ : Finset (Finset S)} {F_star : Finset S}
    (hF_star : F_star ∈ ℱ) {𝒪 : (S → ℝ) → Finset S} (h𝒪 : IsMinCostOracle ℱ 𝒪) (c' : S → ℝ) :
    IsMinCostSolution ℱ F_star c' ↔ setCost c' F_star ≤ setCost c' (𝒪 c') := by
  constructor
  · intro h
    exact h.2 (𝒪 c') (h𝒪 c').1
  · intro hle
    exact ⟨hF_star, fun F hF ↦ hle.trans ((h𝒪 c').2 F hF)⟩

end Basic

section Objectives

variable {S : Type*} [Fintype S]

/-- Weighted bottleneck Hamming distance of a deviation vector `p : S → ℝ` with respect to
weights `w : S → ℝ`, defined as `max ({0} ∪ {w s | s ∈ S, p s ≠ 0})`. -/
noncomputable def bottleneckHamming (w p : S → ℝ) : ℝ := by
  classical
  exact (insert (0 : ℝ) ((Finset.univ.filter fun s ↦ p s ≠ 0).image w)).sup'
    (Finset.insert_nonempty 0 _) id

/-- Definitional formula for `bottleneckHamming`. -/
theorem bottleneckHamming_def (w p : S → ℝ) :
    bottleneckHamming w p =
      by
        classical
        exact (insert (0 : ℝ) ((Finset.univ.filter fun s ↦ p s ≠ 0).image w)).sup'
          (Finset.insert_nonempty 0 _) id := rfl

/-- `bottleneckHamming w p` is always nonnegative. -/
theorem bottleneckHamming_nonneg (w p : S → ℝ) : 0 ≤ bottleneckHamming w p := by
  classical
  rw [bottleneckHamming_def]
  exact Finset.le_sup' (f := id) (Finset.mem_insert_self 0 _)

/-- `bottleneckHamming w p ≤ δ` iff `0 ≤ δ` and every `s` with `p s ≠ 0` satisfies `w s ≤ δ`. -/
theorem bottleneckHamming_le_iff {w p : S → ℝ} {δ : ℝ} :
    bottleneckHamming w p ≤ δ ↔ 0 ≤ δ ∧ ∀ s, p s ≠ 0 → w s ≤ δ := by
  classical
  rw [bottleneckHamming_def, Finset.sup'_le_iff]
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    id_eq]
  constructor
  · intro h
    exact ⟨h 0 (Or.inl rfl), fun s hs ↦ h (w s) (Or.inr ⟨s, hs, rfl⟩)⟩
  · rintro ⟨h0, h⟩ x (rfl | ⟨s, hs, rfl⟩)
    · exact h0
    · exact h s hs

/-- For every `s` with `p s ≠ 0`, `w s ≤ bottleneckHamming w p`. -/
theorem le_bottleneckHamming_of_ne_zero {w p : S → ℝ} {s : S} (hs : p s ≠ 0) :
    w s ≤ bottleneckHamming w p :=
  (bottleneckHamming_le_iff.mp le_rfl).2 s hs

/-- If `w s > bottleneckHamming w p`, then `p s = 0`. -/
theorem eq_zero_of_bottleneckHamming_lt {w p : S → ℝ} {s : S}
    (hs : bottleneckHamming w p < w s) : p s = 0 := by
  by_contra hne
  exact hs.not_ge (le_bottleneckHamming_of_ne_zero hne)

@[simp, grind =] theorem bottleneckHamming_zero (w : S → ℝ) :
    bottleneckHamming w 0 = 0 := by
  apply le_antisymm
  · rw [bottleneckHamming_le_iff]
    exact ⟨le_rfl, fun _ h ↦ (h rfl).elim⟩
  · exact bottleneckHamming_nonneg w 0

/-- Under positive weights `w`, `bottleneckHamming w p ≤ bottleneckHamming w q` holds if and only
if either `p` is identically zero or `q` has a nonzero coordinate whose weight dominates the
weight of every nonzero coordinate of `p`. In particular, the induced order on deviation vectors
is independent of whether `p = 0` is assigned value `0` or `-∞`. -/
theorem bottleneckHamming_le_bottleneckHamming_iff {w : S → ℝ} (hw : ∀ s, 0 < w s)
    (p q : S → ℝ) :
    bottleneckHamming w p ≤ bottleneckHamming w q ↔
      (∀ s, p s = 0) ∨ ∃ s, q s ≠ 0 ∧ ∀ t, p t ≠ 0 → w t ≤ w s := by
  classical
  constructor
  · intro hle
    by_cases hp : ∀ s, p s = 0
    · exact Or.inl hp
    · right
      push Not at hp
      obtain ⟨t₀, ht₀⟩ := hp
      have hpos : 0 < bottleneckHamming w q :=
        (hw t₀).trans_le ((le_bottleneckHamming_of_ne_zero ht₀).trans hle)
      have hq : ∃ s, q s ≠ 0 := by
        by_contra hq0
        push Not at hq0
        have hq_eq : q = 0 := funext hq0
        rw [hq_eq, bottleneckHamming_zero] at hpos
        exact lt_irrefl 0 hpos
      have hne : ((Finset.univ.filter fun s ↦ q s ≠ 0).image w).Nonempty := by
        obtain ⟨s, hs⟩ := hq
        exact ⟨w s, Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩, rfl⟩⟩
      obtain ⟨y, hy_mem, hy_max⟩ :=
        Finset.exists_max_image ((Finset.univ.filter fun s ↦ q s ≠ 0).image w) id hne
      obtain ⟨s, hs_filt, rfl⟩ := Finset.mem_image.mp hy_mem
      have hs_ne : q s ≠ 0 := (Finset.mem_filter.mp hs_filt).2
      have hq_le : bottleneckHamming w q ≤ w s := by
        rw [bottleneckHamming_le_iff]
        refine ⟨(hw s).le, fun t ht ↦ ?_⟩
        exact hy_max (w t)
          (Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩, rfl⟩)
      exact ⟨s, hs_ne, fun t ht ↦ ((le_bottleneckHamming_of_ne_zero ht).trans hle).trans hq_le⟩
  · rintro (hp | ⟨s, hs, hdom⟩)
    · have hp_eq : p = 0 := funext hp
      rw [hp_eq, bottleneckHamming_zero]
      exact bottleneckHamming_nonneg w q
    · rw [bottleneckHamming_le_iff]
      exact ⟨bottleneckHamming_nonneg w q,
        fun t ht ↦ (hdom t ht).trans (le_bottleneckHamming_of_ne_zero hs)⟩

/-- Weighted `ℓ_∞`-norm `‖p‖_{∞, w} = max ({0} ∪ {w s * |p s| | s ∈ S})`. For nonnegative weights
`w`, this coincides with `max_{s ∈ S} (w s * |p s|)` on nonempty `S` and equals `0` on empty `S`.
-/
noncomputable def weightedLInfNorm (w p : S → ℝ) : ℝ := by
  classical
  exact (insert (0 : ℝ) (Finset.univ.image fun s ↦ w s * |p s|)).sup'
    (Finset.insert_nonempty 0 _) id

/-- Definitional formula for `weightedLInfNorm`. -/
theorem weightedLInfNorm_def (w p : S → ℝ) :
    weightedLInfNorm w p =
      by
        classical
        exact (insert (0 : ℝ) (Finset.univ.image fun s ↦ w s * |p s|)).sup'
          (Finset.insert_nonempty 0 _) id := rfl

/-- `weightedLInfNorm w p` is always nonnegative. -/
theorem weightedLInfNorm_nonneg (w p : S → ℝ) : 0 ≤ weightedLInfNorm w p := by
  classical
  rw [weightedLInfNorm_def]
  exact Finset.le_sup' (f := id) (Finset.mem_insert_self 0 _)

/-- `weightedLInfNorm w p ≤ δ` iff `0 ≤ δ` and `w s * |p s| ≤ δ` for all `s`. -/
theorem weightedLInfNorm_le_iff {w p : S → ℝ} {δ : ℝ} :
    weightedLInfNorm w p ≤ δ ↔ 0 ≤ δ ∧ ∀ s, w s * |p s| ≤ δ := by
  classical
  rw [weightedLInfNorm_def, Finset.sup'_le_iff]
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, id_eq]
  constructor
  · intro h
    exact ⟨h 0 (Or.inl rfl), fun s ↦ h (w s * |p s|) (Or.inr ⟨s, rfl⟩)⟩
  · rintro ⟨h0, h⟩ x (rfl | ⟨s, rfl⟩)
    · exact h0
    · exact h s

/-- Pointwise bound `w s * |p s| ≤ weightedLInfNorm w p`. -/
theorem mul_abs_le_weightedLInfNorm (w p : S → ℝ) (s : S) :
    w s * |p s| ≤ weightedLInfNorm w p :=
  (weightedLInfNorm_le_iff.mp le_rfl).2 s

/-- Coordinate bound `|p(s)| ≤ ‖p‖_{∞, w} / w(s)` for positive weights. -/
theorem abs_le_weightedLInfNorm_div {w : S → ℝ} (hw : ∀ s, 0 < w s) (p : S → ℝ) (s : S) :
    |p s| ≤ weightedLInfNorm w p / w s := by
  rw [le_div_iff₀ (hw s), mul_comm]
  exact mul_abs_le_weightedLInfNorm w p s

@[simp, grind =] theorem weightedLInfNorm_zero (w : S → ℝ) :
    weightedLInfNorm w 0 = 0 := by
  apply le_antisymm
  · rw [weightedLInfNorm_le_iff]
    exact ⟨le_rfl, fun s ↦ by simp⟩
  · exact weightedLInfNorm_nonneg w 0

/-- On a nonempty finite ground set with nonnegative weights `w`, `weightedLInfNorm w p` coincides
with `max_{s ∈ S} (w s * |p s|)`. -/
theorem weightedLInfNorm_eq_sup' [Nonempty S] {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (p : S → ℝ) :
    weightedLInfNorm w p =
      by
        classical
        exact (Finset.univ.image fun s ↦ w s * |p s|).sup'
          (Finset.univ_nonempty.image _) id := by
  classical
  apply le_antisymm
  · rw [weightedLInfNorm_le_iff]
    obtain ⟨s₀⟩ := ‹Nonempty S›
    have hmem : ∀ s : S, w s * |p s| ∈ Finset.univ.image fun s ↦ w s * |p s| :=
      fun s ↦ Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩
    refine ⟨?_, fun s ↦ Finset.le_sup' (f := id) (hmem s)⟩
    exact (mul_nonneg (hw s₀) (abs_nonneg (p s₀))).trans (Finset.le_sup' (f := id) (hmem s₀))
  · rw [Finset.sup'_le_iff]
    rintro x hx
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hx
    exact mul_abs_le_weightedLInfNorm w p s

/-- `p` is an optimal deviation vector for `(S, ℱ, F*, c, ℓ, u, H_{∞, w})`. -/
def IsBottleneckOptimal (ℱ : Finset (Finset S)) (F_star : Finset S) (c w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (p : S → ℝ) : Prop :=
  IsFeasibleDeviation ℱ F_star c ℓ u p ∧
    ∀ q, IsFeasibleDeviation ℱ F_star c ℓ u q → bottleneckHamming w p ≤ bottleneckHamming w q

/-- Unfolding characterization of `IsBottleneckOptimal`. -/
@[simp, grind =] theorem isBottleneckOptimal_iff {ℱ : Finset (Finset S)} {F_star : Finset S}
    {c w : S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {p : S → ℝ} :
    IsBottleneckOptimal ℱ F_star c w ℓ u p ↔
      IsFeasibleDeviation ℱ F_star c ℓ u p ∧
        ∀ q, IsFeasibleDeviation ℱ F_star c ℓ u q →
          bottleneckHamming w p ≤ bottleneckHamming w q :=
  Iff.rfl

/-- `p` is an optimal deviation vector for the multiple-cost problem
`(S, ℱ, F*, {cʲ}_{j ∈ ι}, ℓ, u, H_{∞, w})`. -/
def IsMultiBottleneckOptimal {ι : Type*} (ℱ : Finset (Finset S)) (F_star : Finset S)
    (cs : ι → S → ℝ) (w : S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (p : S → ℝ) : Prop :=
  IsMultiFeasibleDeviation ℱ F_star cs ℓ u p ∧
    ∀ q, IsMultiFeasibleDeviation ℱ F_star cs ℓ u q →
      bottleneckHamming w p ≤ bottleneckHamming w q

/-- Unfolding characterization of `IsMultiBottleneckOptimal`. -/
@[simp, grind =] theorem isMultiBottleneckOptimal_iff {ι : Type*} {ℱ : Finset (Finset S)}
    {F_star : Finset S} {cs : ι → S → ℝ} {w : S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ}
    {p : S → ℝ} :
    IsMultiBottleneckOptimal ℱ F_star cs w ℓ u p ↔
      IsMultiFeasibleDeviation ℱ F_star cs ℓ u p ∧
        ∀ q, IsMultiFeasibleDeviation ℱ F_star cs ℓ u q →
          bottleneckHamming w p ≤ bottleneckHamming w q :=
  Iff.rfl

/-- `p` is an optimal deviation vector for `(S, ℱ, F*, c, ℓ, u, ‖·‖_{∞, w})`. -/
def IsLInfOptimal (ℱ : Finset (Finset S)) (F_star : Finset S) (c w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (p : S → ℝ) : Prop :=
  IsFeasibleDeviation ℱ F_star c ℓ u p ∧
    ∀ q, IsFeasibleDeviation ℱ F_star c ℓ u q → weightedLInfNorm w p ≤ weightedLInfNorm w q

/-- Unfolding characterization of `IsLInfOptimal`. -/
@[simp, grind =] theorem isLInfOptimal_iff {ℱ : Finset (Finset S)} {F_star : Finset S}
    {c w : S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {p : S → ℝ} :
    IsLInfOptimal ℱ F_star c w ℓ u p ↔
      IsFeasibleDeviation ℱ F_star c ℓ u p ∧
        ∀ q, IsFeasibleDeviation ℱ F_star c ℓ u q →
          weightedLInfNorm w p ≤ weightedLInfNorm w q :=
  Iff.rfl

/-- `p` is an optimal deviation vector for the multiple-cost problem
`(S, ℱ, F*, {cʲ}_{j ∈ ι}, ℓ, u, ‖·‖_{∞, w})`. -/
def IsMultiLInfOptimal {ι : Type*} (ℱ : Finset (Finset S)) (F_star : Finset S)
    (cs : ι → S → ℝ) (w : S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (p : S → ℝ) : Prop :=
  IsMultiFeasibleDeviation ℱ F_star cs ℓ u p ∧
    ∀ q, IsMultiFeasibleDeviation ℱ F_star cs ℓ u q →
      weightedLInfNorm w p ≤ weightedLInfNorm w q

/-- Unfolding characterization of `IsMultiLInfOptimal`. -/
@[simp, grind =] theorem isMultiLInfOptimal_iff {ι : Type*} {ℱ : Finset (Finset S)}
    {F_star : Finset S} {cs : ι → S → ℝ} {w : S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ}
    {p : S → ℝ} :
    IsMultiLInfOptimal ℱ F_star cs w ℓ u p ↔
      IsMultiFeasibleDeviation ℱ F_star cs ℓ u p ∧
        ∀ q, IsMultiFeasibleDeviation ℱ F_star cs ℓ u q →
          weightedLInfNorm w p ≤ weightedLInfNorm w q :=
  Iff.rfl

end Objectives

end Papers.arxiv_2302_13411
