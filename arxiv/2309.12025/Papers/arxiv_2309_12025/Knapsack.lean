module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dung T. K. Ha, Canh V. Pham, Tan D. Tran,
   Huan X. Hoang, "Robust Approximation Algorithms for Non-monotone $k$-Submodular Maximization
   under a Knapsack Constraint", arXiv:2309.12025 (v1), https://arxiv.org/abs/2309.12025.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2309_12025.Defs
public import Papers.arxiv_2309_12025.Override
public import Papers.arxiv_2309_12025.Submodular

import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Linarith

/-!
# The $\mathsf{kSMK}$ Problem, Knapsack Existence, Ground-Set Splitting, and $\arg\max$

This module formalizes Definition 2 (`KSE.tex`, lines 151–153), the $\mathsf{kSMK}$ problem setup
(Section III, lines 287–292), existence of optimal solutions on finite ground sets, the
large-cost/small-cost partition bound $\mathrm{opt} \le f(\mathbf{o}_1) + f(\mathbf{o}_2)$ and
singleton characterization for items with $c(e) > B/2$ (Section IV.A, lines 338–342, 667–673),
and deterministic finite-coordinate selection `argmaxFin` used by Algorithms 1 and 2 of Dung T. K.
Ha, Canh V. Pham, Tan D. Tran, and Huan X. Hoang, *Robust Approximation Algorithms for
Non-monotone $k$-Submodular Maximization under a Knapsack Constraint* (`arXiv:2309.12025v1`).
-/

public section

namespace Papers.arxiv_2309_12025

open Finset Function Optimization
open scoped BigOperators

section KnapsackProblem

variable {k : ℕ} {V : Type*} [DecidableEq V]

/-- Total cost $c(\mathbf{x}) = \sum_{e \in \mathrm{supp}(\mathbf{x})} c(e) =
\sum_{i \in [k]} \sum_{e \in X_i} c(e)$ of a $k$-set $\mathbf{x}$ under element costs
$c : V \to \mathbb{R}$. -/
def kCost (c : V → ℝ) (x : KSet k V) : ℝ :=
  ∑ e ∈ x.supp, c e

theorem kCost_def (c : V → ℝ) (x : KSet k V) :
    kCost c x = ∑ e ∈ x.supp, c e := by rfl

/-- Equivalent sum-over-components formula
$c(\mathbf{x}) = \sum_{i \in [k]} \sum_{e \in X_i} c(e)$. -/
theorem kCost_eq_sum_parts (c : V → ℝ) (x : KSet k V) :
    kCost c x = ∑ i : Fin k, ∑ e ∈ x.parts i, c e := by
  rw [kCost_def, KSubpartition.supp_def, Finset.sum_biUnion]
  intro i _ j _ hij
  exact x.disjoint_parts_of_ne hij

@[simp, grind =]
theorem kCost_bot (c : V → ℝ) : kCost c (⊥ : KSet k V) = 0 := by
  simp [kCost_def]

@[simp, grind =]
theorem kCost_kSingleton (c : V → ℝ) (e : V) (i : Fin k) :
    kCost c (kSingleton e i) = c e := by
  simp [kCost_def]

/-- Under nonnegative costs $c(e) \ge 0$, the cost of every $k$-set is nonnegative. -/
theorem kCost_nonneg {c : V → ℝ} (hc : ∀ e, 0 ≤ c e) (x : KSet k V) :
    0 ≤ kCost c x := by
  rw [kCost_def]; exact Finset.sum_nonneg fun e _ ↦ hc e

/-- Under nonnegative costs $c(e) \ge 0$, $\mathrm{supp}(\mathbf{x}) \subseteq
\mathrm{supp}(\mathbf{y})$ implies $c(\mathbf{x}) \le c(\mathbf{y})$. -/
theorem kCost_le_of_supp_subset {c : V → ℝ} (hc : ∀ e, 0 ≤ c e) {x y : KSet k V}
    (hsub : x.supp ⊆ y.supp) : kCost c x ≤ kCost c y := by
  rw [kCost_def, kCost_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ hc e

/-- Under nonnegative costs $c(e) \ge 0$, $\mathbf{x} \sqsubseteq \mathbf{y}$ implies
$c(\mathbf{x}) \le c(\mathbf{y})$. -/
theorem kCost_mono {c : V → ℝ} (hc : ∀ e, 0 ≤ c e) {x y : KSet k V} (hxy : x ≤ y) :
    kCost c x ≤ kCost c y :=
  kCost_le_of_supp_subset hc (KSubpartition.supp_mono hxy)

/-- When $\mathrm{supp}(\mathbf{x})$ and $\mathrm{supp}(\mathbf{y})$ are disjoint,
$c(\mathbf{x} \sqcup \mathbf{y}) = c(\mathbf{x}) + c(\mathbf{y})$. -/
theorem kCost_sqcup_of_disjoint_supp (c : V → ℝ) {x y : KSet k V}
    (hdisj : Disjoint x.supp y.supp) :
    kCost c (x.sqcup y) = kCost c x + kCost c y := by
  rw [kCost_def, supp_sqcup_of_disjoint_supp hdisj, Finset.sum_union hdisj,
    ← kCost_def, ← kCost_def]

/-- When $e \notin \mathrm{supp}(\mathbf{x})$,
$c(\mathbf{x} \sqcup (e, i)) = c(\mathbf{x}) + c(e)$. -/
theorem kCost_sqcup_kSingleton_of_notMem_supp (c : V → ℝ) {x : KSet k V} {e : V}
    (he : e ∉ x.supp) (i : Fin k) :
    kCost c (x.sqcup (kSingleton e i)) = kCost c x + c e := by
  have hdisj : Disjoint x.supp (kSingleton e i).supp := by
    rw [supp_kSingleton, Finset.disjoint_singleton_right]
    exact he
  rw [kCost_sqcup_of_disjoint_supp c hdisj, kCost_kSingleton]

/-- Cost of a $k$-set built from a list `ps` with pairwise distinct first coordinates. -/
theorem kCost_kOfPairs_of_nodup (c : V → ℝ) {ps : List (V × Fin k)}
    (hnodup : (ps.map Prod.fst).Nodup) :
    kCost c (kOfPairs ps) = (ps.map fun p ↦ c p.1).sum := by
  induction ps using List.reverseRecOn with
  | nil => simp
  | append_singleton ps p ih =>
    rcases p with ⟨e, i⟩
    rw [List.map_append, List.map_singleton, List.nodup_append] at hnodup
    have he_notMem : e ∉ ps.map Prod.fst := by
      intro he
      exact hnodup.2.2 e he e (List.mem_singleton_self e) rfl
    rw [kOfPairs_append_singleton_of_notMem he_notMem,
      kCost_sqcup_kSingleton_of_notMem_supp c (by simpa using he_notMem),
      ih hnodup.1, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]

/-- A $k$-set $\mathbf{x}$ is **knapsack-feasible** with respect to cost function $c$ and budget
$B$ if $c(\mathbf{x}) \le B$. -/
def IsKnapsackFeasible (c : V → ℝ) (B : ℝ) (x : KSet k V) : Prop :=
  kCost c x ≤ B

@[simp, grind =]
theorem isKnapsackFeasible_iff {c : V → ℝ} {B : ℝ} {x : KSet k V} :
    IsKnapsackFeasible c B x ↔ kCost c x ≤ B := by rfl

/-- The empty $k$-set $\mathbf{0}$ is knapsack-feasible whenever $B \ge 0$. -/
theorem isKnapsackFeasible_bot (c : V → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    IsKnapsackFeasible c B (⊥ : KSet k V) := by
  simpa [IsKnapsackFeasible] using hB

/-- A $k$-set $\mathbf{o}_S$ is an **optimal solution of $\mathsf{kSMK}$ over a ground subset
$S \subseteq V$** if $\mathrm{supp}(\mathbf{o}_S) \subseteq S$, $c(\mathbf{o}_S) \le B$, and
$f(\mathbf{x}) \le f(\mathbf{o}_S)$ for every $k$-set $\mathbf{x}$ with
$\mathrm{supp}(\mathbf{x}) \subseteq S$ and $c(\mathbf{x}) \le B$. -/
def IsKnapsackOptimalOn (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (S : Finset V)
    (o : KSet k V) : Prop :=
  o.supp ⊆ S ∧ IsKnapsackFeasible c B o ∧
    ∀ x : KSet k V, x.supp ⊆ S → IsKnapsackFeasible c B x → f x ≤ f o

theorem isKnapsackOptimalOn_def (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (S : Finset V)
    (o : KSet k V) :
    IsKnapsackOptimalOn f c B S o ↔
      o.supp ⊆ S ∧ IsKnapsackFeasible c B o ∧
        ∀ x : KSet k V, x.supp ⊆ S → IsKnapsackFeasible c B x → f x ≤ f o := by rfl

/-- A $k$-set $\mathbf{o} \in (k+1)^V$ is an **optimal solution of the $\mathsf{kSMK}$ problem**
if $c(\mathbf{o}) \le B$ and $f(\mathbf{x}) \le f(\mathbf{o})$ for every knapsack-feasible
$k$-set $\mathbf{x} \in (k+1)^V$. -/
def IsKnapsackOptimal (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (o : KSet k V) : Prop :=
  IsKnapsackFeasible c B o ∧ ∀ x : KSet k V, IsKnapsackFeasible c B x → f x ≤ f o

theorem isKnapsackOptimal_def (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (o : KSet k V) :
    IsKnapsackOptimal f c B o ↔
      IsKnapsackFeasible c B o ∧ ∀ x : KSet k V, IsKnapsackFeasible c B x → f x ≤ f o := by rfl

/-- On a finite ground set $V$, optimal solutions over `Finset.univ` coincide with global optimal
solutions of $\mathsf{kSMK}$. -/
theorem isKnapsackOptimalOn_univ_iff [Fintype V] {f : KSet k V → ℝ} {c : V → ℝ} {B : ℝ}
    {o : KSet k V} :
    IsKnapsackOptimalOn f c B Finset.univ o ↔ IsKnapsackOptimal f c B o := by
  simp [IsKnapsackOptimalOn, IsKnapsackOptimal, Finset.subset_univ]

/-- On any ground set $V$ with budget $B \ge 0$, every $\mathsf{kSMK}$ subproblem on a finite
subset $S \subseteq V$ attains its maximum. -/
theorem exists_isKnapsackOptimalOn (f : KSet k V → ℝ) (c : V → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (S : Finset V) :
    ∃ o : KSet k V, IsKnapsackOptimalOn f c B S o := by
  classical
  let T := {z : KSet k V // z.supp ⊆ S}
  let toPow (x : T) (i : Fin k) : ↥(S.powerset) :=
    ⟨x.1.parts i, Finset.mem_powerset.mpr ((x.1.subset_supp i).trans x.2)⟩
  have hinj : Function.Injective toPow := fun a b hab ↦
    Subtype.ext (KSubpartition.ext (funext fun i ↦ congrArg Subtype.val (congrFun hab i)))
  have : Finite T := Finite.of_injective toPow hinj
  let _ := Fintype.ofFinite T
  let dom : Finset T := Finset.univ.filter fun x ↦ IsKnapsackFeasible c B x.1
  have hne : dom.Nonempty :=
    ⟨⟨⊥, by simp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isKnapsackFeasible_bot c hB⟩⟩
  rcases Finset.exists_max_image dom (fun x ↦ f x.1) hne with ⟨o, ho_mem, ho_max⟩
  refine ⟨o.1, o.2, (Finset.mem_filter.mp ho_mem).2, fun x hxS hxf ↦ ?_⟩
  exact ho_max ⟨x, hxS⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxf⟩)

/-- On a finite ground set $V$ with budget $B \ge 0$, every $\mathsf{kSMK}$ instance attains an
optimal solution. -/
theorem exists_isKnapsackOptimal [Finite V] (f : KSet k V → ℝ) (c : V → ℝ) {B : ℝ}
    (hB : 0 ≤ B) :
    ∃ o : KSet k V, IsKnapsackOptimal f c B o := by
  let _ := Fintype.ofFinite V
  rcases exists_isKnapsackOptimalOn (k := k) f c hB Finset.univ with ⟨o, ho⟩
  exact ⟨o, isKnapsackOptimalOn_univ_iff.mp ho⟩

/-- Any $k$-set with $|\mathrm{supp}(\mathbf{x})| \le 1$ is either $\mathbf{0}$ or a singleton
$(e, i)$ with $e \in \mathrm{supp}(\mathbf{x})$. -/
theorem eq_bot_or_kSingleton_of_card_supp_le_one {x : KSet k V} (hcard : x.supp.card ≤ 1) :
    x = ⊥ ∨ ∃ e ∈ x.supp, ∃ i : Fin k, x = kSingleton e i := by
  by_cases h0 : x.supp = ∅
  · left
    ext i e
    simp only [KSubpartition.bot_parts, Finset.notMem_empty, iff_false]
    intro he
    have : e ∈ x.supp := x.subset_supp i he
    rw [h0] at this
    exact Finset.notMem_empty e this
  · right
    have hpos : 0 < x.supp.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
    have h1 : x.supp.card = 1 := Nat.le_antisymm hcard hpos
    rcases Finset.card_eq_one.mp h1 with ⟨e, he_eq⟩
    have he_supp : e ∈ x.supp := by rw [he_eq]; exact Finset.mem_singleton_self e
    rcases KSubpartition.mem_supp_iff.mp he_supp with ⟨i, hei⟩
    refine ⟨e, he_supp, i, ?_⟩
    ext j u
    rw [kSingleton_parts]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, Finset.mem_singleton]
      constructor
      · intro hu
        have hus : u ∈ x.supp := x.subset_supp j hu
        rw [he_eq, Finset.mem_singleton] at hus
        exact hus
      · rintro rfl; exact hei
    · simp only [hji, ↓reduceIte, Finset.notMem_empty, iff_false]
      intro hu
      have hus : u ∈ x.supp := x.subset_supp j hu
      rw [he_eq, Finset.mem_singleton] at hus
      exact x.notMem_parts_of_mem_of_ne (Ne.symm hji) hei (hus ▸ hu)

/-- Any knapsack-feasible $k$-set supported on items of cost $> B/2$ has support cardinality at
most $1$. -/
theorem card_supp_le_one_of_gt_half_budget {c : V → ℝ} {B : ℝ} (hB : 0 ≤ B) {x : KSet k V}
    (hgt : ∀ e ∈ x.supp, B / 2 < c e) (hfeas : IsKnapsackFeasible c B x) :
    x.supp.card ≤ 1 := by
  by_contra hlt
  have htwo : 1 < x.supp.card := Nat.lt_of_not_ge hlt
  rcases Finset.one_lt_card.mp htwo with ⟨e₁, he₁, e₂, he₂, hne⟩
  have hsub : {e₁, e₂} ⊆ x.supp := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | h'
    · exact he₁
    · rw [Finset.mem_singleton] at h'; exact h' ▸ he₂
  have hnonneg : ∀ e ∈ x.supp, 0 ≤ c e := fun e he ↦ by linarith [hgt e he]
  have hsum : c e₁ + c e₂ ≤ kCost c x := by
    have hpair : (∑ e ∈ ({e₁, e₂} : Finset V), c e) = c e₁ + c e₂ := by
      rw [Finset.sum_pair hne]
    rw [← hpair, kCost_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ ↦ hnonneg e he
  have hb1 : B / 2 < c e₁ := hgt e₁ he₁
  have hb2 : B / 2 < c e₂ := hgt e₂ he₂
  have hfeas' : kCost c x ≤ B := hfeas
  linarith

/-- Splitting an optimal solution $\mathbf{o}$ across a disjoint cover $V_1, V_2$ yields
$f(\mathbf{o}) \le f(\mathbf{o}_1) + f(\mathbf{o}_2)$ when $f$ is normalized and $k$-submodular
and costs are nonnegative. -/
theorem isKnapsackOptimal_le_add_split {f : KSet k V → ℝ} (hf : IsKSubmodular f) (hf0 : f ⊥ = 0)
    {c : V → ℝ} (hc : ∀ e, 0 ≤ c e) {B : ℝ} {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂)
    {o o₁ o₂ : KSet k V} (hcov : o.supp ⊆ V₁ ∪ V₂)
    (ho : IsKnapsackFeasible c B o) (ho₁ : IsKnapsackOptimalOn f c B V₁ o₁)
    (ho₂ : IsKnapsackOptimalOn f c B V₂ o₂) :
    f o ≤ f o₁ + f o₂ := by
  let o'₁ := kRestrict o V₁
  let o'₂ := kRestrict o V₂
  have hdisj' : Disjoint o'₁.supp o'₂.supp := by
    dsimp [o'₁, o'₂]
    rw [supp_kRestrict, supp_kRestrict]
    exact hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  have ho_eq : o'₁.sqcup o'₂ = o := sqcup_kRestrict_of_disjoint o hdisj hcov
  have hsplit : f o ≤ f o'₁ + f o'₂ := by
    rw [← ho_eq]
    exact join_le_add_of_disjoint hf hf0 hdisj'
  have ho'₁_feas : IsKnapsackFeasible c B o'₁ :=
    (kCost_mono hc (kRestrict_le o V₁)).trans ho
  have ho'₂_feas : IsKnapsackFeasible c B o'₂ :=
    (kCost_mono hc (kRestrict_le o V₂)).trans ho
  have ho'₁_sub : o'₁.supp ⊆ V₁ := by
    dsimp [o'₁]; rw [supp_kRestrict]; exact Finset.inter_subset_right
  have ho'₂_sub : o'₂.supp ⊆ V₂ := by
    dsimp [o'₂]; rw [supp_kRestrict]; exact Finset.inter_subset_right
  exact hsplit.trans (add_le_add (ho₁.2.2 o'₁ ho'₁_sub ho'₁_feas) (ho₂.2.2 o'₂ ho'₂_sub ho'₂_feas))

/-- Deterministic $\arg\max_{i \in [k]} g(i)$ obtained by a single left-to-right scan over
`List.finRange k` when `0 < k`. -/
noncomputable def argmaxFin {k : ℕ} (hk : 0 < k) (g : Fin k → ℝ) : Fin k := by
  classical
  exact (List.finRange k).foldl (fun best j ↦ if g best < g j then j else best) ⟨0, hk⟩

private lemma foldl_argmax_le (g : Fin k → ℝ) (xs : List (Fin k)) (init : Fin k) :
    g init ≤ g (xs.foldl (fun best j ↦ if g best < g j then j else best) init) ∧
      ∀ j ∈ xs, g j ≤ g (xs.foldl (fun best j ↦ if g best < g j then j else best) init) := by
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih =>
    dsimp only [List.foldl_cons]
    let next := if g init < g a then a else init
    have h1 : g init ≤ g next := by
      dsimp [next]
      split_ifs with h
      · exact h.le
      · exact le_rfl
    have h2 : g a ≤ g next := by
      dsimp [next]
      split_ifs with h
      · exact le_rfl
      · exact le_of_not_gt h
    rcases ih next with ⟨hinit, hmem⟩
    refine ⟨h1.trans hinit, fun j hj ↦ ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact h2.trans hinit
    · exact hmem j hj'

/-- Every coordinate `j : Fin k` satisfies `g j ≤ g (argmaxFin hk g)`. -/
theorem le_argmaxFin {k : ℕ} (hk : 0 < k) (g : Fin k → ℝ) (j : Fin k) :
    g j ≤ g (argmaxFin hk g) := by
  classical
  have h := (foldl_argmax_le g (List.finRange k) ⟨0, hk⟩).2 j (List.mem_finRange j)
  simpa only [argmaxFin] using h

end KnapsackProblem

end Papers.arxiv_2309_12025
