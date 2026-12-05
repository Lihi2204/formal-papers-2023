module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jezdimir Milosevic, Mathieu Dahan, Saurabh
   Amin, Henrik Sandberg, "Strategic Monitoring of Networked Systems with Heterogeneous Security
   Levels", arXiv:2304.04131, https://arxiv.org/abs/2304.04131v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.SubsetMarginal
public import PaperLib.Optimization.GameTheory.ZeroSum
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Geometry.Convex.ConvexSpace.Topology

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strategic Network Monitoring: Actions, Payoffs, and Node Bases

This module formalizes the core game-theoretic model, mixed monitoring strategies, marginal
inclusion probabilities, node bases, and surrogate location post-security levels under standard
Lean axioms for Milosevic–Dahan–Amin–Sandberg (`arXiv:2304.04131v1`):

- **Actions, monitoring sets, and post-security levels**: `Action`, `monitoredSet`, `postSecurity`,
  `expectedPostSecurity`, `monitoringObj`, and `monitoringValue` (`\eqref{eq:P}`, $(\mathcal{M})$),
  together with attainment via compactness of `Convexity.StdSimplex` and minimax duality via
  `GameTheory.vonNeumann_minimax` (`monitoringValue_eq_minimaxValue`,
  `monitoringValue_le_expectation`).
- **Node bases, marginal probabilities, and location criticalities**: `marginalProb` (reusing
  `Optimization.finsetMarginal`), `nodeBasis` ($\mathcal{X}(\sigma^1)$), `locCriticality`
  ($\overline{\varphi}_x$), `locPostSecurity` ($\bar{f}$), `expectedLocPostSecurity`, and the
  marginal expectation identity (`expectedLocPostSecurity_eq`).

## Main declarations

- `Papers.arxiv_2304_04131.Action`, `emptyAction`, `monitoredSet`, `postSecurity`,
  `expectedPostSecurity`, `monitoringObj`, `monitoringValue`, `exists_isMaxOn_monitoringObj`,
  `monitoringObj_le_monitoringValue`, `monitoringValue_le_one`, `monitoringValue_eq_minimaxValue`,
  `monitoringValue_le_expectation`.
- `Papers.arxiv_2304_04131.marginalProb`, `nodeBasis`, `mem_nodeBasis_iff_marginalProb_pos`,
  `locCriticality`, `locPostSecurity`, `expectedLocPostSecurity`, `expectedLocPostSecurity_eq`.

## Source correspondence

- `TCNS_Manuscript.tex` Section 2 (`section:game`, lines 275–373, `\eqref{eq:P}`): `Action`,
  `monitoredSet`, `postSecurity`, `expectedPostSecurity`, `monitoringObj`, `monitoringValue`,
  `exists_isMaxOn_monitoringObj`, `monitoringValue_eq_minimaxValue`,
  `monitoringValue_le_expectation`.
- `TCNS_Manuscript.tex` Section 3.1 & 3.3 (lines 391–406, `\eqref{marg_f}`): `marginalProb`,
  `nodeBasis`, `locCriticality`, `locPostSecurity`, `expectedLocPostSecurity`,
  `expectedLocPostSecurity_eq`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2304_04131

/-- Pointwise finite infima of continuous real-valued functions remain continuous. -/
lemma continuous_finset_inf' {α X : Type*} [TopologicalSpace X]
    (f : α → X → ℝ) (hf : ∀ a, Continuous (f a)) :
    ∀ (s : Finset α) (hs : s.Nonempty), Continuous (fun x ↦ s.inf' hs (fun a ↦ f a x)) := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
  | @insert a t _ ih =>
    intro hs
    by_cases ht : t.Nonempty
    · have hfn : (fun x ↦ (insert a t).inf' hs (fun b ↦ f b x)) =
          fun x ↦ min (f a x) (t.inf' ht (fun b ↦ f b x)) := by
        ext x; exact Finset.inf'_insert ht _
      rw [hfn]
      exact (hf a).min (ih ht)
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp ht
      simpa using hf a

section ActionsAndMonitoring

variable {𝒰 𝒳 : Type*}

/-- Feasible pure sensor placement of cardinality at most $r$:
$\mathcal{A} = \{X \subseteq \mathcal{X} \mid |X| \le r\}$. -/
abbrev Action (𝒳 : Type*) (r : ℕ) :=
  {X : Finset 𝒳 // X.card ≤ r}

/-- The empty sensor placement belongs to `Action 𝒳 r` for every $r \in \mathbb{N}$. -/
def emptyAction (𝒳 : Type*) (r : ℕ) : Action 𝒳 r :=
  ⟨∅, Nat.zero_le r⟩

@[simp]
lemma val_emptyAction (𝒳 : Type*) (r : ℕ) : (emptyAction 𝒳 r).1 = ∅ := by
  rfl

/-- The space of feasible sensor placements `Action 𝒳 r` is inhabited by `emptyAction 𝒳 r`. -/
scoped instance instNonemptyAction (𝒳 : Type*) (r : ℕ) : Nonempty (Action 𝒳 r) :=
  ⟨emptyAction 𝒳 r⟩

/-- Intersecting a feasible sensor placement with a subset $C \subseteq \mathcal{X}$ preserves the
cardinality bound $r$. -/
def restrictAction [DecidableEq 𝒳] (C : Finset 𝒳) {r : ℕ} (X : Action 𝒳 r) : Action 𝒳 r :=
  ⟨X.1 ∩ C, (Finset.card_le_card Finset.inter_subset_left).trans X.2⟩

@[simp]
lemma val_restrictAction [DecidableEq 𝒳] (C : Finset 𝒳) {r : ℕ} (X : Action 𝒳 r) :
    (restrictAction C X).1 = X.1 ∩ C := by
  rfl

variable [DecidableEq 𝒰]

/-- Components monitored by placing sensors at locations $X \subseteq \mathcal{X}$:
$U_X = \bigcup_{x \in X} U_x$. -/
def monitoredSet (U : 𝒳 → Finset 𝒰) (X : Finset 𝒳) : Finset 𝒰 :=
  X.biUnion U

lemma monitoredSet_def (U : 𝒳 → Finset 𝒰) :
    monitoredSet U = fun X ↦ X.biUnion U := by
  rfl

@[simp, grind =]
lemma mem_monitoredSet_iff {U : 𝒳 → Finset 𝒰} {X : Finset 𝒳} {u : 𝒰} :
    u ∈ monitoredSet U X ↔ ∃ x ∈ X, u ∈ U x := by
  simp [monitoredSet]

@[simp]
lemma monitoredSet_empty (U : 𝒳 → Finset 𝒰) : monitoredSet U ∅ = ∅ := by
  simp [monitoredSet]

@[simp]
lemma monitoredSet_singleton (U : 𝒳 → Finset 𝒰) (x : 𝒳) : monitoredSet U {x} = U x := by
  simp [monitoredSet]

lemma monitoredSet_mono {U : 𝒳 → Finset 𝒰} {X Y : Finset 𝒳} (hXY : X ⊆ Y) :
    monitoredSet U X ⊆ monitoredSet U Y := by
  intro u hu
  rcases mem_monitoredSet_iff.mp hu with ⟨x, hxX, huU⟩
  exact mem_monitoredSet_iff.mpr ⟨x, hXY hxX, huU⟩

/-- Post-security level
$f(X, u) = \varphi_u \mathbf{1}_{\{u \notin U_X\}} + \mathbf{1}_{\{u \in U_X\}}$
of component $u \in \mathcal{U}$ under sensor placement $X \subseteq \mathcal{X}$. -/
def postSecurity (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (X : Finset 𝒳) (u : 𝒰) : ℝ :=
  if u ∈ monitoredSet U X then 1 else φ u

lemma postSecurity_def (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) :
    postSecurity U φ = fun X u ↦ if u ∈ monitoredSet U X then 1 else φ u := by
  rfl

lemma postSecurity_apply (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (X : Finset 𝒳) (u : 𝒰) :
    postSecurity U φ X u = if u ∈ monitoredSet U X then 1 else φ u := by
  rfl

/-- Indicator formulation
$f(X, u) = \varphi_u \mathbf{1}_{\{u \notin U_X\}} + \mathbf{1}_{\{u \in U_X\}}$. -/
lemma postSecurity_eq_indicator (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (X : Finset 𝒳) (u : 𝒰) :
    postSecurity U φ X u =
      φ u * (if u ∉ monitoredSet U X then 1 else 0) +
        if u ∈ monitoredSet U X then 1 else 0 := by
  rw [postSecurity_apply]
  split_ifs <;> ring

lemma postSecurity_nonneg {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ0 : ∀ u, 0 ≤ φ u)
    (X : Finset 𝒳) (u : 𝒰) : 0 ≤ postSecurity U φ X u := by
  rw [postSecurity_apply]
  split_ifs
  · exact zero_le_one
  · exact hφ0 u

lemma postSecurity_le_one {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1)
    (X : Finset 𝒳) (u : 𝒰) : postSecurity U φ X u ≤ 1 := by
  rw [postSecurity_apply]
  split_ifs
  · exact le_rfl
  · exact hφ1 u

lemma postSecurity_mono_subset {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1)
    {X Y : Finset 𝒳} (hXY : X ⊆ Y) (u : 𝒰) :
    postSecurity U φ X u ≤ postSecurity U φ Y u := by
  rw [postSecurity_apply, postSecurity_apply]
  split_ifs with hX hY hY
  · exact le_rfl
  · exact absurd (monitoredSet_mono hXY hX) hY
  · exact hφ1 u
  · exact le_rfl

variable [Fintype 𝒳]

/-- Expected post-security level $\mathbb{E}_{X \sim \sigma}[f(X, u)]$ of component $u$ under a
mixed monitoring strategy $\sigma \in \Delta^1$. -/
def expectedPostSecurity (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r : ℕ}
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) (u : 𝒰) : ℝ :=
  ∑ X : Action 𝒳 r, σ.weights X * postSecurity U φ X.1 u

lemma expectedPostSecurity_def (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r : ℕ} :
    expectedPostSecurity U φ (r := r) =
      fun σ u ↦ ∑ X : Action 𝒳 r, σ.weights X * postSecurity U φ X.1 u := by
  rfl

lemma expectedPostSecurity_apply (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r : ℕ}
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) (u : 𝒰) :
    expectedPostSecurity U φ σ u = ∑ X : Action 𝒳 r, σ.weights X * postSecurity U φ X.1 u := by
  rfl

@[simp]
lemma expectedPostSecurity_single (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r : ℕ}
    (X₀ : Action 𝒳 r) (u : 𝒰) :
    expectedPostSecurity U φ (Convexity.StdSimplex.single (R := ℝ) X₀) u =
      postSecurity U φ X₀.1 u := by
  rw [expectedPostSecurity_apply, Finset.sum_eq_single X₀]
  · simp [Convexity.StdSimplex.single]
  · intro X _ hne
    simp [Convexity.StdSimplex.single, hne]
  · intro hmem
    exact absurd (Finset.mem_univ X₀) hmem

lemma expectedPostSecurity_nonneg {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ0 : ∀ u, 0 ≤ φ u) {r : ℕ}
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) (u : 𝒰) :
    0 ≤ expectedPostSecurity U φ σ u := by
  rw [expectedPostSecurity_apply]
  exact Finset.sum_nonneg fun X _ ↦ mul_nonneg (σ.weights_nonneg X) (postSecurity_nonneg hφ0 X.1 u)

lemma expectedPostSecurity_le_one {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1) {r : ℕ}
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) (u : 𝒰) :
    expectedPostSecurity U φ σ u ≤ 1 := by
  rw [expectedPostSecurity_apply]
  calc
    ∑ X : Action 𝒳 r, σ.weights X * postSecurity U φ X.1 u ≤
        ∑ X : Action 𝒳 r, σ.weights X * 1 := by
      refine Finset.sum_le_sum fun X _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (postSecurity_le_one hφ1 X.1 u) (σ.weights_nonneg X)
    _ = 1 := by simp [σ.total_of_fintype]

lemma continuous_expectedPostSecurity (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) (u : 𝒰) :
    Continuous (fun σ : Convexity.StdSimplex ℝ (Action 𝒳 r) ↦ expectedPostSecurity U φ σ u) := by
  have h : (fun σ : Convexity.StdSimplex ℝ (Action 𝒳 r) ↦ expectedPostSecurity U φ σ u) =
      fun σ ↦ ∑ X : Action 𝒳 r, σ.weights X * postSecurity U φ X.1 u := by rfl
  rw [h]
  fun_prop

variable [Fintype 𝒰]

/-- Objective of the network monitoring problem $(\mathcal{M})$: the lowest expected
post-security level across all components in $\mathcal{U}$ (defaulting to $1$ if $\mathcal{U}$
is empty). -/
def monitoringObj (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ)
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) : ℝ :=
  if h : (Finset.univ : Finset 𝒰).Nonempty then
    Finset.univ.inf' h (expectedPostSecurity U φ σ)
  else 1

lemma monitoringObj_def (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) :
    monitoringObj U φ r = fun σ ↦
      if h : (Finset.univ : Finset 𝒰).Nonempty then
        Finset.univ.inf' h (expectedPostSecurity U φ σ)
      else 1 := by
  rfl

@[simp]
lemma monitoringObj_of_nonempty (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) [Nonempty 𝒰]
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) :
    monitoringObj U φ r σ = Finset.univ.inf' Finset.univ_nonempty (expectedPostSecurity U φ σ) := by
  simp [monitoringObj]

lemma monitoringObj_le_expectedPostSecurity [Nonempty 𝒰] (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ)
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) (u : 𝒰) :
    monitoringObj U φ r σ ≤ expectedPostSecurity U φ σ u := by
  rw [monitoringObj_of_nonempty]
  exact Finset.inf'_le _ (Finset.mem_univ u)

lemma le_monitoringObj_iff [Nonempty 𝒰] {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r : ℕ}
    {σ : Convexity.StdSimplex ℝ (Action 𝒳 r)} {c : ℝ} :
    c ≤ monitoringObj U φ r σ ↔ ∀ u : 𝒰, c ≤ expectedPostSecurity U φ σ u := by
  rw [monitoringObj_of_nonempty, Finset.le_inf'_iff]
  simp

lemma monitoringObj_nonneg {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ0 : ∀ u, 0 ≤ φ u) (r : ℕ)
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) :
    0 ≤ monitoringObj U φ r σ := by
  by_cases h : (Finset.univ : Finset 𝒰).Nonempty
  · obtain ⟨u, _⟩ := h
    have _ : Nonempty 𝒰 := ⟨u⟩
    rw [le_monitoringObj_iff]
    exact fun v ↦ expectedPostSecurity_nonneg hφ0 σ v
  · simp [monitoringObj, h]

lemma continuous_monitoringObj (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) :
    Continuous (monitoringObj U φ r) := by
  by_cases h : (Finset.univ : Finset 𝒰).Nonempty
  · have heq : monitoringObj U φ r = fun σ ↦ Finset.univ.inf' h (expectedPostSecurity U φ σ) := by
      ext σ; simp [monitoringObj, h]
    rw [heq]
    exact continuous_finset_inf' (fun u σ ↦ expectedPostSecurity U φ σ u)
      (fun u ↦ continuous_expectedPostSecurity U φ r u) Finset.univ h
  · have heq : monitoringObj U φ r = fun _ ↦ (1 : ℝ) := by
      ext σ; simp [monitoringObj, h]
    rw [heq]
    exact continuous_const

/-- Optimal value $z^*_{(\mathcal{M})}$ of the network monitoring problem $(\mathcal{M})$. -/
noncomputable def monitoringValue (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) : ℝ :=
  sSup (monitoringObj U φ r '' Set.univ)

lemma monitoringValue_def (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) :
    monitoringValue U φ r = sSup (monitoringObj U φ r '' Set.univ) := by
  rfl

/-- Compactness ensures that `monitoringValue U φ r` is attained by an optimal mixed strategy
$\sigma^{1^*} \in \Delta^1$. -/
theorem exists_isMaxOn_monitoringObj (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) :
    ∃ σ : Convexity.StdSimplex ℝ (Action 𝒳 r),
      IsMaxOn (monitoringObj U φ r) Set.univ σ ∧ monitoringObj U φ r σ = monitoringValue U φ r := by
  obtain ⟨σ, _, hmax⟩ :=
    isCompact_univ.exists_isMaxOn
      (Set.univ_nonempty : (Set.univ : Set (Convexity.StdSimplex ℝ (Action 𝒳 r))).Nonempty)
      (continuous_monitoringObj U φ r).continuousOn
  have heq : monitoringObj U φ r σ = monitoringValue U φ r := by
    refine le_antisymm ?_ ?_
    · refine le_csSup ?_ ⟨σ, Set.mem_univ σ, rfl⟩
      exact ⟨monitoringObj U φ r σ, by rintro _ ⟨σ', -, rfl⟩; exact hmax (Set.mem_univ σ')⟩
    · refine csSup_le (Set.Nonempty.image _ Set.univ_nonempty) ?_
      rintro _ ⟨σ', -, rfl⟩
      exact hmax (Set.mem_univ σ')
  exact ⟨σ, hmax, heq⟩

/-- Every mixed monitoring strategy achieves objective at most `monitoringValue U φ r`. -/
theorem monitoringObj_le_monitoringValue (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ)
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) :
    monitoringObj U φ r σ ≤ monitoringValue U φ r := by
  obtain ⟨σ', hmax, heq⟩ := exists_isMaxOn_monitoringObj U φ r
  rw [← heq]
  exact hmax (Set.mem_univ σ)

/-- When component security levels are nonnegative, `monitoringValue U φ r` is nonnegative. -/
theorem monitoringValue_nonneg {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ0 : ∀ u, 0 ≤ φ u) (r : ℕ) :
    0 ≤ monitoringValue U φ r :=
  (monitoringObj_nonneg hφ0 r (Convexity.StdSimplex.single (emptyAction 𝒳 r))).trans
    (monitoringObj_le_monitoringValue U φ r _)

/-- When all initial security levels are at most $1$, the optimal monitoring value is at most
$1$. -/
theorem monitoringValue_le_one {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1) (r : ℕ) :
    monitoringValue U φ r ≤ 1 := by
  obtain ⟨σ, _, heq⟩ := exists_isMaxOn_monitoringObj U φ r
  rw [← heq]
  by_cases h : (Finset.univ : Finset 𝒰).Nonempty
  · obtain ⟨u, _⟩ := h
    have _ : Nonempty 𝒰 := ⟨u⟩
    exact (monitoringObj_le_expectedPostSecurity U φ r σ u).trans
      (expectedPostSecurity_le_one hφ1 σ u)
  · simp [monitoringObj, h]

/-- Strong minimax duality for $(\mathcal{M})$: $z^*_{(\mathcal{M})}$ equals the mixed minimax
value of the two-player zero-sum game with attacker row player $\Delta^2$ and defender column
player $\Delta^1$. -/
theorem monitoringValue_eq_minimaxValue [Nonempty 𝒰] (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) :
    monitoringValue U φ r =
      GameTheory.minimaxValue Set.univ Set.univ
        (GameTheory.matrixBilinearPayoff
          (fun (u : 𝒰) (X : Action 𝒳 r) ↦ postSecurity U φ X.1 u)) := by
  set B : 𝒰 → Action 𝒳 r → ℝ := fun u X ↦ postSecurity U φ X.1 u
  have hobj : ∀ σ : Convexity.StdSimplex ℝ (Action 𝒳 r),
      monitoringObj U φ r σ =
        sInf ((fun q : Convexity.StdSimplex ℝ 𝒰 ↦ GameTheory.matrixBilinearPayoff B q σ) ''
          Set.univ) := by
    intro σ
    rw [GameTheory.sInf_matrixBilinearPayoff_eq_inf' B σ, monitoringObj_of_nonempty]
    congr 1
    ext u
    rw [expectedPostSecurity_apply]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    exact (mul_comm _ _).symm
  have hmaximin : monitoringValue U φ r =
      GameTheory.maximinValue Set.univ Set.univ (GameTheory.matrixBilinearPayoff B) := by
    rw [monitoringValue_def, GameTheory.maximinValue_def]
    congr 1
    ext v
    simp_rw [hobj]
  exact hmaximin.trans (GameTheory.vonNeumann_minimax B)

/-- Upper bound on $z^*_{(\mathcal{M})}$ from any mixed attacker strategy $q \in \Delta^2$:
$z^*_{(\mathcal{M})} \le \max_{X \in \mathcal{A}} \mathbb{E}_{u \sim q}[f(X, u)]$. -/
theorem monitoringValue_le_expectation [Nonempty 𝒰] (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ)
    (q : Convexity.StdSimplex ℝ 𝒰) :
    monitoringValue U φ r ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun X : Action 𝒳 r ↦ ∑ u : 𝒰, q.weights u * postSecurity U φ X.1 u) := by
  set B : 𝒰 → Action 𝒳 r → ℝ := fun u X ↦ postSecurity U φ X.1 u
  rw [monitoringValue_eq_minimaxValue, GameTheory.minimaxValue_def]
  rw [← GameTheory.sSup_matrixBilinearPayoff_eq_sup' B q]
  refine csInf_le ?_ ⟨q, Set.mem_univ q, rfl⟩
  refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun u ↦ B u (emptyAction 𝒳 r)), ?_⟩
  rintro _ ⟨q', -, rfl⟩
  dsimp only
  rw [GameTheory.sSup_matrixBilinearPayoff_eq_sup'
    (fun (u : 𝒰) (X : Action 𝒳 r) ↦ postSecurity U φ X.1 u) q']
  refine le_trans ?_ (Finset.le_sup' (fun X : Action 𝒳 r ↦ ∑ u : 𝒰, q'.weights u * B u X)
    (Finset.mem_univ (emptyAction 𝒳 r)))
  calc
    Finset.univ.inf' Finset.univ_nonempty (fun u ↦ B u (emptyAction 𝒳 r)) =
        ∑ u : 𝒰, q'.weights u *
          Finset.univ.inf' Finset.univ_nonempty (fun u ↦ B u (emptyAction 𝒳 r)) := by
      rw [← Finset.sum_mul, q'.total_of_fintype, one_mul]
    _ ≤ ∑ u : 𝒰, q'.weights u * B u (emptyAction 𝒳 r) := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ u)) (q'.weights_nonneg u)

/-- Lower bound on any attacker distribution's pure best-response value: for every $q \in \Delta^2$,
$\max_{X \in \mathcal{A}} \mathbb{E}_{u \sim q}[f(X, u)] \ge z^*_{(\mathcal{M})}$. -/
theorem monitoringValue_le_max_pure_response [Nonempty 𝒰] (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ)
    (q : Convexity.StdSimplex ℝ 𝒰) :
    ∃ X : Action 𝒳 r,
      monitoringValue U φ r ≤ ∑ u : 𝒰, q.weights u * postSecurity U φ X.1 u := by
  obtain ⟨X, _, hX⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Action 𝒳 r))
    (fun X : Action 𝒳 r ↦ ∑ u : 𝒰, q.weights u * postSecurity U φ X.1 u)
  exact ⟨X, (monitoringValue_le_expectation U φ r q).trans hX.le⟩

end ActionsAndMonitoring

section MarginalAndNodeBasis

variable {𝒰 𝒳 : Type*}

/-- Marginal probability $\mathbb{P}_{X \sim \sigma^1}(x \in X)$ that location $x \in \mathcal{X}$
receives a sensor under mixed strategy $\sigma^1 \in \Delta^1$. -/
abbrev marginalProb [DecidableEq 𝒳] {r : ℕ}
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) (x : 𝒳) : ℝ :=
  Optimization.finsetMarginal σ x

lemma marginalProb_def [DecidableEq 𝒳] {r : ℕ}
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) (x : 𝒳) :
    marginalProb σ x = Optimization.finsetMarginal σ x := by
  rfl

lemma marginalProb_nonneg [DecidableEq 𝒳] {r : ℕ}
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) (x : 𝒳) :
    0 ≤ marginalProb σ x :=
  Optimization.finsetMarginal_nonneg σ x

lemma marginalProb_le_one [DecidableEq 𝒳] {r : ℕ}
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) (x : 𝒳) :
    marginalProb σ x ≤ 1 :=
  Optimization.finsetMarginal_le_one σ x

lemma marginalProb_single [DecidableEq 𝒳] {r : ℕ} (X : Action 𝒳 r) (x : 𝒳) :
    marginalProb (Convexity.StdSimplex.single (R := ℝ) X) x = if x ∈ X.1 then 1 else 0 :=
  Optimization.finsetMarginal_single X x

lemma sum_marginalProb_le [Fintype 𝒳] [DecidableEq 𝒳] {r : ℕ}
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) :
    ∑ x : 𝒳, marginalProb σ x ≤ (r : ℝ) :=
  Optimization.sum_finsetMarginal_le_card (fun _ h ↦ h) σ

/-- Restricting a mixed strategy to $C \subseteq \mathcal{X}$ preserves marginals inside $C$ and
sets marginals outside $C$ to $0$. -/
lemma marginalProb_map_restrictAction [DecidableEq 𝒳] (C : Finset 𝒳) {r : ℕ}
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) (x : 𝒳) :
    marginalProb (σ.map (restrictAction C)) x = if x ∈ C then marginalProb σ x else 0 := by
  rw [marginalProb_def, Optimization.finsetMarginal_apply, Convexity.StdSimplex.weights_map]
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> ring)]
  by_cases hxC : x ∈ C
  · simp [hxC, marginalProb_def, Optimization.finsetMarginal_apply]
  · simp [hxC]

/-- Node basis $\mathcal{X}(\sigma^1) = \bigcup_{X \in \mathrm{supp}(\sigma^1)} X$ of locations
monitored with positive probability under $\sigma^1$. -/
def nodeBasis [DecidableEq 𝒳] {r : ℕ}
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) : Finset 𝒳 :=
  σ.weights.support.biUnion Subtype.val

lemma nodeBasis_def [DecidableEq 𝒳] {r : ℕ}
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) :
    nodeBasis σ = σ.weights.support.biUnion Subtype.val := by
  rfl

@[simp, grind =]
lemma mem_nodeBasis_iff [DecidableEq 𝒳] {r : ℕ}
    {σ : Convexity.StdSimplex ℝ (Action 𝒳 r)} {x : 𝒳} :
    x ∈ nodeBasis σ ↔ ∃ X ∈ σ.weights.support, x ∈ X.1 := by
  simp [nodeBasis]

lemma mem_nodeBasis_iff_marginalProb_pos [DecidableEq 𝒳] {r : ℕ}
    {σ : Convexity.StdSimplex ℝ (Action 𝒳 r)} {x : 𝒳} :
    x ∈ nodeBasis σ ↔ 0 < marginalProb σ x := by
  refine ⟨?_, ?_⟩
  · intro hx
    rcases mem_nodeBasis_iff.mp hx with ⟨X₀, hX₀, hxX₀⟩
    rw [marginalProb_def, Optimization.finsetMarginal_apply, Finsupp.sum]
    have hpos : 0 < σ.weights X₀ :=
      lt_of_le_of_ne (σ.weights_nonneg X₀) (Finsupp.mem_support_iff.mp hX₀).symm
    have hle : σ.weights X₀ ≤
        ∑ X ∈ σ.weights.support, (if x ∈ X.1 then σ.weights X else 0) := by
      have hterm : (if x ∈ X₀.1 then σ.weights X₀ else 0) = σ.weights X₀ := by simp [hxX₀]
      rw [← hterm]
      exact Finset.single_le_sum (f := fun X : Action 𝒳 r ↦ if x ∈ X.1 then σ.weights X else 0)
        (fun X _ ↦ by split_ifs; exacts [σ.weights_nonneg X, le_rfl]) hX₀
    exact lt_of_lt_of_le hpos hle
  · intro hpos
    by_contra hxnot
    have hzero : marginalProb σ x = 0 := by
      refine Optimization.finsetMarginal_eq_zero_of_not_mem_support fun X hX hxX ↦ ?_
      exact hxnot (mem_nodeBasis_iff.mpr ⟨X, hX, hxX⟩)
    linarith

lemma marginalProb_eq_zero_of_not_mem_nodeBasis [DecidableEq 𝒳] {r : ℕ}
    {σ : Convexity.StdSimplex ℝ (Action 𝒳 r)} {x : 𝒳} (hx : x ∉ nodeBasis σ) :
    marginalProb σ x = 0 := by
  refine Optimization.finsetMarginal_eq_zero_of_not_mem_support fun X hX hxX ↦ ?_
  exact hx (mem_nodeBasis_iff.mpr ⟨X, hX, hxX⟩)

lemma nodeBasis_map_restrictAction_subset [DecidableEq 𝒳] (C : Finset 𝒳) {r : ℕ}
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) :
    nodeBasis (σ.map (restrictAction C)) ⊆ C := by
  intro x hx
  rw [mem_nodeBasis_iff_marginalProb_pos, marginalProb_map_restrictAction] at hx
  by_contra hxC
  simp [hxC] at hx

@[simp]
lemma nodeBasis_single [DecidableEq 𝒳] {r : ℕ} (X : Action 𝒳 r) :
    nodeBasis (Convexity.StdSimplex.single (R := ℝ) X) = X.1 := by
  ext x
  simp [nodeBasis, Convexity.StdSimplex.single]

lemma monitoredSet_nodeBasis_eq [DecidableEq 𝒰] [DecidableEq 𝒳] {r : ℕ}
    (U : 𝒳 → Finset 𝒰) (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) :
    monitoredSet U (nodeBasis σ) = σ.weights.support.biUnion fun X ↦ monitoredSet U X.1 := by
  ext u
  simp only [mem_monitoredSet_iff, mem_nodeBasis_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨x, ⟨X, hX, hxX⟩, huU⟩
    exact ⟨X, hX, x, hxX, huU⟩
  · rintro ⟨X, hX, x, hxX, huU⟩
    exact ⟨x, ⟨X, hX, hxX⟩, huU⟩

lemma expectedPostSecurity_eq_of_not_mem_monitoredSet_nodeBasis
    [Fintype 𝒳] [DecidableEq 𝒳] [DecidableEq 𝒰] {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r : ℕ}
    {σ : Convexity.StdSimplex ℝ (Action 𝒳 r)} {u : 𝒰}
    (hu : u ∉ monitoredSet U (nodeBasis σ)) :
    expectedPostSecurity U φ σ u = φ u := by
  rw [expectedPostSecurity_apply]
  calc
    ∑ X : Action 𝒳 r, σ.weights X * postSecurity U φ X.1 u =
        ∑ X : Action 𝒳 r, σ.weights X * φ u := by
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      by_cases hX : σ.weights X = 0
      · simp [hX]
      · have hXsupp : X ∈ σ.weights.support := Finsupp.mem_support_iff.mpr hX
        have huX : u ∉ monitoredSet U X.1 := by
          intro hum
          apply hu
          rw [monitoredSet_nodeBasis_eq]
          exact Finset.mem_biUnion.mpr ⟨X, hXsupp, hum⟩
        simp [postSecurity_apply, huX]
    _ = (∑ X : Action 𝒳 r, σ.weights X) * φ u := (Finset.sum_mul _ _ _).symm
    _ = φ u := by rw [σ.total_of_fintype, one_mul]

/-- Location criticality $\overline{\varphi}_x = \min_{u \in U_x} \varphi_u$, returning $1$ on
empty monitoring sets. -/
noncomputable def locCriticality (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (x : 𝒳) : ℝ :=
  if h : (U x).Nonempty then (U x).inf' h φ else 1

lemma locCriticality_def (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) :
    locCriticality U φ = fun x ↦ if h : (U x).Nonempty then (U x).inf' h φ else 1 := by
  rfl

@[simp]
lemma locCriticality_of_nonempty {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {x : 𝒳} (h : (U x).Nonempty) :
    locCriticality U φ x = (U x).inf' h φ := by
  simp [locCriticality, h]

lemma locCriticality_le {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {x : 𝒳} {u : 𝒰} (hu : u ∈ U x) :
    locCriticality U φ x ≤ φ u := by
  have hne : (U x).Nonempty := ⟨u, hu⟩
  rw [locCriticality_of_nonempty hne]
  exact Finset.inf'_le φ hu

lemma exists_mem_locCriticality_eq {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {x : 𝒳}
    (h : (U x).Nonempty) :
    ∃ u ∈ U x, φ u = locCriticality U φ x := by
  obtain ⟨u, hu, heq⟩ := Finset.exists_mem_eq_inf' h φ
  exact ⟨u, hu, by rw [locCriticality_of_nonempty h, heq]⟩

lemma locCriticality_nonneg {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ0 : ∀ u, 0 ≤ φ u) (x : 𝒳) :
    0 ≤ locCriticality U φ x := by
  by_cases h : (U x).Nonempty
  · obtain ⟨u, _, hu⟩ := exists_mem_locCriticality_eq h
    rw [← hu]; exact hφ0 u
  · simp [locCriticality, h]

lemma locCriticality_le_one {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1) (x : 𝒳) :
    locCriticality U φ x ≤ 1 := by
  by_cases h : (U x).Nonempty
  · obtain ⟨u, _, hu⟩ := exists_mem_locCriticality_eq h
    rw [← hu]; exact hφ1 u
  · simp [locCriticality, h]

lemma locCriticality_lt_one {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {x : 𝒳} (h : (U x).Nonempty)
    (hφlt : ∀ u, φ u < 1) :
    locCriticality U φ x < 1 := by
  obtain ⟨u, _, hu⟩ := exists_mem_locCriticality_eq h
  rw [← hu]; exact hφlt u

/-- Surrogate location post-security
$\bar{f}(X, x) = \overline{\varphi}_x \mathbf{1}_{\{x \notin X\}} + \mathbf{1}_{\{x \in X\}}$. -/
noncomputable def locPostSecurity [DecidableEq 𝒳] (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ)
    (X : Finset 𝒳) (x : 𝒳) : ℝ :=
  if x ∈ X then 1 else locCriticality U φ x

lemma locPostSecurity_def [DecidableEq 𝒳] (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) :
    locPostSecurity U φ = fun X x ↦ if x ∈ X then 1 else locCriticality U φ x := by
  rfl

lemma locPostSecurity_apply [DecidableEq 𝒳] (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ)
    (X : Finset 𝒳) (x : 𝒳) :
    locPostSecurity U φ X x = if x ∈ X then 1 else locCriticality U φ x := by
  rfl

lemma locPostSecurity_le_postSecurity [DecidableEq 𝒳] [DecidableEq 𝒰]
    {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1)
    {x : 𝒳} {u : 𝒰} (hu : u ∈ U x) (X : Finset 𝒳) :
    locPostSecurity U φ X x ≤ postSecurity U φ X u := by
  rw [locPostSecurity_apply, postSecurity_apply]
  split_ifs with hx hmon hmon
  · exact le_rfl
  · exact absurd (mem_monitoredSet_iff.mpr ⟨x, hx, hu⟩) hmon
  · exact (locCriticality_le hu).trans (hφ1 u)
  · exact locCriticality_le hu

lemma locPostSecurity_le_one [DecidableEq 𝒳] {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hφ1 : ∀ u, φ u ≤ 1) (X : Finset 𝒳) (x : 𝒳) :
    locPostSecurity U φ X x ≤ 1 := by
  rw [locPostSecurity_apply]
  split_ifs
  · exact le_rfl
  · exact locCriticality_le_one hφ1 x

/-- Expected surrogate location post-security $\mathbb{E}_{X \sim \sigma^1}[\bar{f}(X, x)]$. -/
noncomputable def expectedLocPostSecurity [Fintype 𝒳] [DecidableEq 𝒳]
    (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r : ℕ}
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) (x : 𝒳) : ℝ :=
  ∑ X : Action 𝒳 r, σ.weights X * locPostSecurity U φ X.1 x

lemma expectedLocPostSecurity_def [Fintype 𝒳] [DecidableEq 𝒳]
    (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r : ℕ} :
    expectedLocPostSecurity U φ (r := r) =
      fun σ x ↦ ∑ X : Action 𝒳 r, σ.weights X * locPostSecurity U φ X.1 x := by
  rfl

lemma expectedLocPostSecurity_apply [Fintype 𝒳] [DecidableEq 𝒳]
    (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r : ℕ}
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) (x : 𝒳) :
    expectedLocPostSecurity U φ σ x =
      ∑ X : Action 𝒳 r, σ.weights X * locPostSecurity U φ X.1 x := by
  rfl

/-- Expected surrogate location post-security depends on $\sigma^1$ solely through the marginal
probability $\mathbb{P}_{X \sim \sigma^1}(x \in X)$:
$\mathbb{E}_{X \sim \sigma^1}[\bar{f}(X, x)] =
\overline{\varphi}_x + (1 - \overline{\varphi}_x)\mathbb{P}_{X \sim \sigma^1}(x \in X)$. -/
theorem expectedLocPostSecurity_eq [Fintype 𝒳] [DecidableEq 𝒳]
    (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r : ℕ}
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) (x : 𝒳) :
    expectedLocPostSecurity U φ σ x =
      locCriticality U φ x + (1 - locCriticality U φ x) * marginalProb σ x := by
  rw [expectedLocPostSecurity_apply]
  have hpoint : ∀ X : Action 𝒳 r,
      σ.weights X * locPostSecurity U φ X.1 x =
        σ.weights X * locCriticality U φ x +
          (1 - locCriticality U φ x) * (if x ∈ X.1 then σ.weights X else 0) := by
    intro X
    rw [locPostSecurity_apply]
    split_ifs <;> ring
  simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.sum_mul, σ.total_of_fintype, one_mul,
    ← Finset.mul_sum]
  rw [marginalProb_def, Optimization.finsetMarginal_eq_sum_univ]

lemma expectedLocPostSecurity_le_expectedPostSecurity
    [Fintype 𝒳] [DecidableEq 𝒳] [DecidableEq 𝒰]
    {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1) {r : ℕ}
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) {x : 𝒳} {u : 𝒰} (hu : u ∈ U x) :
    expectedLocPostSecurity U φ σ x ≤ expectedPostSecurity U φ σ u := by
  rw [expectedLocPostSecurity_apply, expectedPostSecurity_apply]
  refine Finset.sum_le_sum fun X _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (locPostSecurity_le_postSecurity hφ1 hu X.1) (σ.weights_nonneg X)

lemma expectedLocPostSecurity_eq_locCriticality_of_not_mem_nodeBasis
    [Fintype 𝒳] [DecidableEq 𝒳] (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r : ℕ}
    {σ : Convexity.StdSimplex ℝ (Action 𝒳 r)} {x : 𝒳} (hx : x ∉ nodeBasis σ) :
    expectedLocPostSecurity U φ σ x = locCriticality U φ x := by
  rw [expectedLocPostSecurity_eq, marginalProb_eq_zero_of_not_mem_nodeBasis hx, mul_zero, add_zero]

lemma expectedLocPostSecurity_le_one [Fintype 𝒳] [DecidableEq 𝒳]
    {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1) {r : ℕ}
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) (x : 𝒳) :
    expectedLocPostSecurity U φ σ x ≤ 1 := by
  rw [expectedLocPostSecurity_apply]
  calc
    ∑ X : Action 𝒳 r, σ.weights X * locPostSecurity U φ X.1 x ≤
        ∑ X : Action 𝒳 r, σ.weights X * 1 := by
      refine Finset.sum_le_sum fun X _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (locPostSecurity_le_one hφ1 X.1 x) (σ.weights_nonneg X)
    _ = 1 := by simp [σ.total_of_fintype]

lemma continuous_expectedLocPostSecurity [Fintype 𝒳] [DecidableEq 𝒳]
    (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) (x : 𝒳) :
    Continuous (fun σ : Convexity.StdSimplex ℝ (Action 𝒳 r) ↦
      expectedLocPostSecurity U φ σ x) := by
  have h : (fun σ : Convexity.StdSimplex ℝ (Action 𝒳 r) ↦
      expectedLocPostSecurity U φ σ x) =
      fun σ ↦ ∑ X : Action 𝒳 r, σ.weights X * locPostSecurity U φ X.1 x := by rfl
  rw [h]
  fun_prop

end MarginalAndNodeBasis

end Papers.arxiv_2304_04131
