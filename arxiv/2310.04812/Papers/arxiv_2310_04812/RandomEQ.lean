module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hunter Chase, James Freitag, Lev Reyzin,
   "Applications of Littlestone dimension to query learning and to compression",
   arXiv:2310.04812 (v1), https://arxiv.org/abs/2310.04812v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04812.ThicketGraph

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Thicket Max-Min Algorithm (Subsection 2.1)

This module formalizes Subsection 2.1 (`\label{app:Thicketminmax}`, lines 233–243) of Chase,
Freitag, and Reyzin, *Applications of Littlestone dimension to query learning and to compression*
(`arXiv:2310.04812v1`), including the thicket max-min algorithm, Theorem 2.10 bounding expected
equivalence queries by $2\,\mathrm{Ldim}(\mathcal{C})$, the sharp Markov lower bound on
positive-drop probability, and an explicit `Fin 4` counterexample to the intermediate positive-drop
probability claim in the paper's proof.

## Main declarations

- `Papers.arxiv_2310_04812.thicketMaxMinQuery`,
  `Papers.arxiv_2310_04812.thicketMaxMinQuery_mem`,
  `Papers.arxiv_2310_04812.queryRank_le_queryRank_thicketMaxMinQuery`,
  `Papers.arxiv_2310_04812.half_le_queryRank_thicketMaxMinQuery`: Subsection 2.1 query selection.
- `Papers.arxiv_2310_04812.target_mem_restrictPoint`,
  `Papers.arxiv_2310_04812.query_notMem_restrictPoint_of_mem_symmDiff`,
  `Papers.arxiv_2310_04812.ncard_restrictPoint_lt_of_mem_symmDiffFinset`: version-space update.
- `Papers.arxiv_2310_04812.expectedThicketQueries`,
  `Papers.arxiv_2310_04812.expectedTotalThicketQueries`,
  `Papers.arxiv_2310_04812.expectedThicketQueries_le_two_mul_littlestoneDim`: expected number of
  random-counterexample equivalence queries $T(\mathcal{C})$ and Theorem 2.10.
- `Papers.arxiv_2310_04812.posDropProb`,
  `Papers.arxiv_2310_04812.one_div_two_mul_littlestoneDim_le_posDropProb`,
  `Papers.arxiv_2310_04812.half_le_posDropProb_of_littlestoneDim_eq_one`,
  `Papers.arxiv_2310_04812.exists_littlestoneDim_two_posDropProb_lt_half`: positive-drop
  probability, sharp Markov lower bound, and `Fin 4` counterexample.
-/

public section

namespace Papers.arxiv_2310_04812

open ProbabilityTheory

/-! ### Subsection 2.1: The Thicket Max-Min Algorithm -/

/-- Every nonempty concept class $\mathcal{C}$ on a finite domain contains a concept $A \in
\mathcal{C}$ maximizing `queryRank C μ`. -/
lemma exists_max_queryRank {X : Type*} [Fintype X] {C : Set (X → Bool)}
    (hne : C.Nonempty) (μ : X → ℝ) :
    ∃ A ∈ C, ∀ B ∈ C, queryRank C μ B ≤ queryRank C μ A := by
  classical
  obtain ⟨A₀, hA₀⟩ := hne
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image C.toFinite.toFinset (queryRank C μ)
    ⟨A₀, C.toFinite.mem_toFinset.mpr hA₀⟩
  exact ⟨A, C.toFinite.mem_toFinset.mp hA,
    fun B hB ↦ hmax B (C.toFinite.mem_toFinset.mpr hB)⟩

/-- **Thicket max-min query selection rule** (Subsection 2.1, line 237):
$A = \arg\max_{A \in \mathcal{C}} (\min_{B \in \mathcal{C} \setminus \{A\}} d_{\mathcal{C}}(A, B))$,
selecting a concept in $\mathcal{C}$ of maximum query rank when $\mathcal{C}$ is nonempty. -/
noncomputable def thicketMaxMinQuery {X : Type*} [Fintype X] (C : Set (X → Bool))
    (μ : X → ℝ) : X → Bool := by
  classical
  exact if hne : C.Nonempty then (exists_max_queryRank hne μ).choose else fun _ ↦ false

/-- When $\mathcal{C}$ is nonempty, `thicketMaxMinQuery C μ` belongs to $\mathcal{C}$. -/
theorem thicketMaxMinQuery_mem {X : Type*} [Fintype X] {C : Set (X → Bool)}
    (hne : C.Nonempty) (μ : X → ℝ) : thicketMaxMinQuery C μ ∈ C := by
  classical
  simp only [thicketMaxMinQuery, hne, ↓reduceDIte]
  exact (exists_max_queryRank hne μ).choose_spec.1

/-- `thicketMaxMinQuery C μ` maximizes `queryRank C μ` over all concepts $B \in \mathcal{C}$. -/
theorem queryRank_le_queryRank_thicketMaxMinQuery {X : Type*} [Fintype X]
    {C : Set (X → Bool)} {μ : X → ℝ} {B : X → Bool} (hB : B ∈ C) :
    queryRank C μ B ≤ queryRank C μ (thicketMaxMinQuery C μ) := by
  classical
  have hne : C.Nonempty := ⟨B, hB⟩
  simp only [thicketMaxMinQuery, hne, ↓reduceDIte]
  exact (exists_max_queryRank hne μ).choose_spec.2 B hB

/-- By Theorem 2.9, the concept selected by `thicketMaxMinQuery C μ` on any
nonempty class $\mathcal{C}$ has query rank at least $1 / 2$. -/
theorem half_le_queryRank_thicketMaxMinQuery {X : Type*} [Fintype X] {C : Set (X → Bool)}
    (hne : C.Nonempty) {μ : X → ℝ} (hμ_nonneg : ∀ x : X, 0 ≤ μ x)
    (hμ_pos : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → 0 < ∑ x ∈ conceptSymmDiffFinset A B, μ x) :
    ((1 / 2 : ℝ) : WithTop ℝ) ≤ queryRank C μ (thicketMaxMinQuery C μ) := by
  obtain ⟨A, hA, hrank⟩ := exists_half_le_queryRank hne hμ_nonneg hμ_pos
  exact hrank.trans (queryRank_le_queryRank_thicketMaxMinQuery hA)

/-- Against every concept $B \in \mathcal{C}$ distinct from `thicketMaxMinQuery C μ`, the thicket
edge weight from `thicketMaxMinQuery C μ` to $B$ is at least $1 / 2$. -/
theorem half_le_thicketWeight_thicketMaxMinQuery {X : Type*} [Fintype X]
    {C : Set (X → Bool)} {μ : X → ℝ} (hμ_nonneg : ∀ x : X, 0 ≤ μ x)
    (hμ_pos : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → 0 < ∑ x ∈ conceptSymmDiffFinset A B, μ x)
    {B : X → Bool} (hB : B ∈ C) (hne : thicketMaxMinQuery C μ ≠ B) :
    (1 / 2 : ℝ) ≤ thicketWeight C μ (thicketMaxMinQuery C μ) B :=
  WithTop.coe_le_coe.mp
    ((half_le_queryRank_thicketMaxMinQuery ⟨B, hB⟩ hμ_nonneg hμ_pos).trans
      (queryRank_le (thicketMaxMinQuery C μ) hB hne))

/-- The target concept remains in the updated version space $\mathcal{C}_{a = \mathrm{target}(a)}$
after any counterexample $a \in X$. -/
theorem target_mem_restrictPoint {X : Type*} {C : Set (X → Bool)} {target : X → Bool}
    (ht : target ∈ C) (a : X) : target ∈ restrictPoint C a (target a) :=
  mem_restrictPoint_iff.mpr ⟨ht, rfl⟩

/-- Any queried concept $A$ that disagrees with `target` at $a \in \Delta(A, \mathrm{target})$ is
eliminated from the updated version space $\mathcal{C}_{a = \mathrm{target}(a)}$. -/
theorem query_notMem_restrictPoint_of_mem_symmDiff {X : Type*} {C : Set (X → Bool)}
    {A target : X → Bool} {a : X} (ha : a ∈ conceptSymmDiff A target) :
    A ∉ restrictPoint C a (target a) :=
  fun h ↦ (mem_conceptSymmDiff_iff.mp ha) (mem_restrictPoint_iff.mp h).2

/-- Conditioning $\mathcal{C}$ on a counterexample $a \in \Delta(A, \mathrm{target})$ to a query
$A \in \mathcal{C}$ strictly decreases the cardinality of $\mathcal{C}$. -/
theorem ncard_restrictPoint_lt_of_mem_symmDiff {X : Type*} [Finite X] {C : Set (X → Bool)}
    {A target : X → Bool} (hA : A ∈ C) {a : X} (ha : a ∈ conceptSymmDiff A target) :
    (restrictPoint C a (target a)).ncard < C.ncard :=
  Set.ncard_lt_ncard (ssubset_iff_subset_not_subset.mpr ⟨restrictPoint_subset C a (target a),
    fun hsub ↦ query_notMem_restrictPoint_of_mem_symmDiff ha (hsub hA)⟩) C.toFinite

/-- Finite-domain specialization of `ncard_restrictPoint_lt_of_mem_symmDiff` for
$a \in \mathrm{conceptSymmDiffFinset}\,A\,\mathrm{target}$. -/
theorem ncard_restrictPoint_lt_of_mem_symmDiffFinset {X : Type*} [Fintype X]
    {C : Set (X → Bool)} {A target : X → Bool} (hA : A ∈ C) {a : X}
    (ha : a ∈ conceptSymmDiffFinset A target) :
    (restrictPoint C a (target a)).ncard < C.ncard :=
  ncard_restrictPoint_lt_of_mem_symmDiff hA
    (mem_conceptSymmDiff_iff.mpr (mem_conceptSymmDiffFinset_iff.mp ha))

/-- For any concept class $\mathcal{C}$ on a finite domain, the Littlestone dimension of the sliced
class $\mathcal{C}_{a = B(a)}$ equals $\mathrm{Ldim}(\mathcal{C}) - u(B, a)$ in $\mathbb{R}$. -/
theorem cast_littlestoneDim_restrictPoint_eq {X : Type*} [Finite X] (C : Set (X → Bool))
    (B : X → Bool) (a : X) :
    (littlestoneDim (restrictPoint C a (B a)) : ℝ) =
      (littlestoneDim C : ℝ) - (dimDrop C B a : ℝ) := by
  have hle := littlestoneDim_restrictPoint_le
    (bddAbove_hasLittlestoneDimGe_of_finite C.toFinite) a (B a)
  have hnat : littlestoneDim (restrictPoint C a (B a)) + dimDrop C B a = littlestoneDim C := by
    rw [dimDrop_def]; omega
  have hcast : (littlestoneDim (restrictPoint C a (B a)) : ℝ) + (dimDrop C B a : ℝ) =
      (littlestoneDim C : ℝ) := by exact_mod_cast hnat
  linarith

/-- **Expected number of counterexample queries $T(\mathcal{C})$** (Subsection 2.1, line 238)
made by the thicket max-min algorithm before identifying `target` in $\mathcal{C}$. -/
noncomputable def expectedThicketQueries {X : Type*} [Fintype X] (C : Set (X → Bool))
    (μ : X → ℝ) (target : X → Bool) : ℝ := by
  classical
  exact if h : target ∈ C ∧ thicketMaxMinQuery C μ ≠ target then
    1 + ((conceptSymmDiffFinset (thicketMaxMinQuery C μ) target).attach.sum fun a ↦
        μ a.1 * expectedThicketQueries (restrictPoint C a.1 (target a.1)) μ target) /
      (∑ a ∈ conceptSymmDiffFinset (thicketMaxMinQuery C μ) target, μ a)
  else 0
termination_by C.ncard
decreasing_by
  exact ncard_restrictPoint_lt_of_mem_symmDiffFinset (thicketMaxMinQuery_mem ⟨target, h.1⟩ μ) a.2

/-- When `target ∉ C`, `expectedThicketQueries C μ target = 0`. -/
@[simp]
theorem expectedThicketQueries_of_notMem {X : Type*} [Fintype X] {C : Set (X → Bool)}
    (μ : X → ℝ) {target : X → Bool} (ht : target ∉ C) :
    expectedThicketQueries C μ target = 0 := by rw [expectedThicketQueries]; simp [ht]

/-- When `thicketMaxMinQuery C μ = target`, `expectedThicketQueries C μ target = 0`. -/
@[simp]
theorem expectedThicketQueries_of_query_eq {X : Type*} [Fintype X] {C : Set (X → Bool)}
    (μ : X → ℝ) {target : X → Bool} (hq : thicketMaxMinQuery C μ = target) :
    expectedThicketQueries C μ target = 0 := by rw [expectedThicketQueries]; simp [hq]

/-- Recursive unfolding equation for `expectedThicketQueries C μ target` when `target ∈ C` and
`thicketMaxMinQuery C μ ≠ target`. -/
theorem expectedThicketQueries_of_query_ne {X : Type*} [Fintype X] {C : Set (X → Bool)}
    (μ : X → ℝ) {target : X → Bool} (ht : target ∈ C)
    (hq : thicketMaxMinQuery C μ ≠ target) :
    expectedThicketQueries C μ target =
      1 + (∑ a ∈ conceptSymmDiffFinset (thicketMaxMinQuery C μ) target,
          μ a * expectedThicketQueries (restrictPoint C a (target a)) μ target) /
        (∑ a ∈ conceptSymmDiffFinset (thicketMaxMinQuery C μ) target, μ a) := by
  rw [expectedThicketQueries]; split_ifs with h
  · rw [Finset.sum_attach (conceptSymmDiffFinset (thicketMaxMinQuery C μ) target)
      (fun a ↦ μ a * expectedThicketQueries (restrictPoint C a (target a)) μ target)]
  · exact (h ⟨ht, hq⟩).elim

/-- `expectedThicketQueries C μ target` is nonnegative whenever $\mu \ge 0$. -/
theorem expectedThicketQueries_nonneg {X : Type*} [Fintype X] (C : Set (X → Bool))
    {μ : X → ℝ} (hμ_nonneg : ∀ x : X, 0 ≤ μ x) (target : X → Bool) :
    0 ≤ expectedThicketQueries C μ target := by
  classical
  suffices ∀ n : ℕ, ∀ C' : Set (X → Bool), C'.ncard = n →
      0 ≤ expectedThicketQueries C' μ target from this C.ncard C rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro C' hcard
    by_cases h : target ∈ C' ∧ thicketMaxMinQuery C' μ ≠ target
    · rw [expectedThicketQueries_of_query_ne μ h.1 h.2]
      have hA := thicketMaxMinQuery_mem ⟨target, h.1⟩ μ
      have hnum : 0 ≤ ∑ a ∈ conceptSymmDiffFinset (thicketMaxMinQuery C' μ) target,
          μ a * expectedThicketQueries (restrictPoint C' a (target a)) μ target :=
        Finset.sum_nonneg fun a ha ↦ mul_nonneg (hμ_nonneg a)
          (ih _ (hcard ▸ ncard_restrictPoint_lt_of_mem_symmDiffFinset hA ha) _ rfl)
      have hden : 0 ≤ ∑ a ∈ conceptSymmDiffFinset (thicketMaxMinQuery C' μ) target, μ a :=
        Finset.sum_nonneg fun a _ ↦ hμ_nonneg a
      linarith [div_nonneg hnum hden]
    · rw [expectedThicketQueries]; split_ifs; exact le_rfl

/-- Total expected number of equivalence queries (including the final confirming query when
`thicketMaxMinQuery` outputs `target ∈ C`). -/
noncomputable def expectedTotalThicketQueries {X : Type*} [Fintype X] (C : Set (X → Bool))
    (μ : X → ℝ) (target : X → Bool) : ℝ :=
  by classical exact if target ∈ C then 1 + expectedThicketQueries C μ target else 0

/-- Unfolding formula for `expectedTotalThicketQueries`. -/
lemma expectedTotalThicketQueries_def {X : Type*} [Fintype X] (C : Set (X → Bool))
    (μ : X → ℝ) (target : X → Bool) :
    expectedTotalThicketQueries C μ target =
      by classical exact if target ∈ C then 1 + expectedThicketQueries C μ target else 0 := by
  unfold expectedTotalThicketQueries; rfl

/-- **Theorem 2.10** (Subsection 2.1, line 240): The expected number of queries $T(\mathcal{C})$
before the thicket max-min algorithm identifies any concept $\mathrm{target} \in \mathcal{C}$ is at
most $2\,\mathrm{Ldim}(\mathcal{C})$. -/
theorem expectedThicketQueries_le_two_mul_littlestoneDim {X : Type*} [Fintype X]
    {C : Set (X → Bool)} {μ : X → ℝ} (hμ_nonneg : ∀ x : X, 0 ≤ μ x)
    (hμ_pos : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → 0 < ∑ x ∈ conceptSymmDiffFinset A B, μ x)
    {target : X → Bool} (htarget : target ∈ C) :
    expectedThicketQueries C μ target ≤ 2 * (littlestoneDim C : ℝ) := by
  suffices ∀ n : ℕ, ∀ C' : Set (X → Bool), C'.ncard = n → C' ⊆ C → target ∈ C' →
      expectedThicketQueries C' μ target ≤ 2 * (littlestoneDim C' : ℝ) from
    this C.ncard C rfl Set.Subset.rfl htarget
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro C' hcard hsub ht'
    let A := thicketMaxMinQuery C' μ
    have hA : A ∈ C' := thicketMaxMinQuery_mem ⟨target, ht'⟩ μ
    have hμ_pos' : ∀ U ∈ C', ∀ V ∈ C', U ≠ V → 0 < ∑ x ∈ conceptSymmDiffFinset U V, μ x :=
      fun U hU V hV hUV ↦ hμ_pos U (hsub hU) V (hsub hV) hUV
    by_cases hq : A = target
    · rw [expectedThicketQueries_of_query_eq μ hq]; positivity
    · rw [expectedThicketQueries_of_query_ne μ ht' hq]
      let Δ := conceptSymmDiffFinset A target
      have hS_pos : 0 < ∑ a ∈ Δ, μ a := hμ_pos' A hA target ht' hq
      have hweight := half_le_thicketWeight_thicketMaxMinQuery hμ_nonneg hμ_pos' ht' hq
      rw [thicketWeight_def, le_div_iff₀ hS_pos] at hweight
      have hrec_le : ∀ a ∈ Δ,
          μ a * expectedThicketQueries (restrictPoint C' a (target a)) μ target ≤
            μ a * (2 * (littlestoneDim C' : ℝ) - 2 * (dimDrop C' target a : ℝ)) := fun a ha ↦ by
        have hih := ih _ (hcard ▸ ncard_restrictPoint_lt_of_mem_symmDiffFinset hA ha)
          (restrictPoint C' a (target a)) rfl ((restrictPoint_subset C' a (target a)).trans hsub)
          (target_mem_restrictPoint ht' a)
        rw [cast_littlestoneDim_restrictPoint_eq C' target a] at hih
        exact mul_le_mul_of_nonneg_left (by linarith) (hμ_nonneg a)
      have hsum_le :
          ∑ a ∈ Δ, μ a * expectedThicketQueries (restrictPoint C' a (target a)) μ target ≤
            (2 * (littlestoneDim C' : ℝ) - 1) * ∑ a ∈ Δ, μ a := by
        calc
          ∑ a ∈ Δ, μ a * expectedThicketQueries (restrictPoint C' a (target a)) μ target
            ≤ ∑ a ∈ Δ, μ a * (2 * (littlestoneDim C' : ℝ) - 2 * (dimDrop C' target a : ℝ)) :=
              Finset.sum_le_sum hrec_le
          _ = 2 * (littlestoneDim C' : ℝ) * (∑ a ∈ Δ, μ a) -
              2 * (∑ a ∈ Δ, μ a * (dimDrop C' target a : ℝ)) := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← mul_assoc,
                mul_comm _ (2 : ℝ), mul_assoc, ← Finset.mul_sum]; ring
          _ ≤ 2 * (littlestoneDim C' : ℝ) * (∑ a ∈ Δ, μ a) - (∑ a ∈ Δ, μ a) := by linarith
          _ = (2 * (littlestoneDim C' : ℝ) - 1) * ∑ a ∈ Δ, μ a := by ring
      linarith [(div_le_iff₀ hS_pos).mpr hsum_le]

/-- Total expected equivalence queries (including the final `yes` query) is at most
$2\,\mathrm{Ldim}(\mathcal{C}) + 1$. -/
theorem expectedTotalThicketQueries_le {X : Type*} [Fintype X] {C : Set (X → Bool)}
    {μ : X → ℝ} (hμ_nonneg : ∀ x : X, 0 ≤ μ x)
    (hμ_pos : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → 0 < ∑ x ∈ conceptSymmDiffFinset A B, μ x)
    {target : X → Bool} (htarget : target ∈ C) :
    expectedTotalThicketQueries C μ target ≤ 2 * (littlestoneDim C : ℝ) + 1 := by
  classical
  simp only [expectedTotalThicketQueries_def, htarget, ↓reduceIte]
  linarith [expectedThicketQueries_le_two_mul_littlestoneDim hμ_nonneg hμ_pos htarget]

/-! ### Positive-Drop Probability Bound and `Fin 4` Counterexample for Theorem 2.10 / 3.1 Proofs -/

/-- Probability under $\mu|_{\Delta(A, B)}$ that a random counterexample $a \in \Delta(A, B)$ to
query $A$ against target $B$ produces a positive Littlestone dimension drop $u(B, a) \ge 1$. -/
noncomputable def posDropProb {X : Type*} [Fintype X] (C : Set (X → Bool)) (μ : X → ℝ)
    (A B : X → Bool) : ℝ :=
  (∑ a ∈ (conceptSymmDiffFinset A B).filter (fun x ↦ 1 ≤ dimDrop C B x), μ a) /
    (∑ a ∈ conceptSymmDiffFinset A B, μ a)

/-- Unfolding formula for `posDropProb C μ A B`. -/
lemma posDropProb_def {X : Type*} [Fintype X] (C : Set (X → Bool)) (μ : X → ℝ)
    (A B : X → Bool) :
    posDropProb C μ A B =
      (∑ a ∈ (conceptSymmDiffFinset A B).filter (fun x ↦ 1 ≤ dimDrop C B x), μ a) /
        (∑ a ∈ conceptSymmDiffFinset A B, μ a) := by
  unfold posDropProb; rfl

/-- Every single-step Littlestone dimension drop is bounded above by
$\mathrm{Ldim}(\mathcal{C})$. -/
lemma dimDrop_le_littlestoneDim {X : Type*} (C : Set (X → Bool)) (B : X → Bool) (a : X) :
    dimDrop C B a ≤ littlestoneDim C := by
  rw [dimDrop_def]; exact Nat.sub_le _ _

/-- **Markov upper bound on expected dimension drop**: for concepts $A \neq B$ and
$\mu \ge 0$, `thicketWeight C μ A B ≤ (littlestoneDim C : ℝ) * posDropProb C μ A B`. -/
theorem thicketWeight_le_littlestoneDim_mul_posDropProb {X : Type*} [Fintype X]
    (C : Set (X → Bool)) {μ : X → ℝ} (hμ_nonneg : ∀ x : X, 0 ≤ μ x)
    {A B : X → Bool} (_hAB : A ≠ B) :
    thicketWeight C μ A B ≤ (littlestoneDim C : ℝ) * posDropProb C μ A B := by
  rw [thicketWeight_def, posDropProb_def, ← mul_div_assoc,
    Finset.mul_sum, Finset.sum_filter]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ ↦ ?_)
    (Finset.sum_nonneg fun a _ ↦ hμ_nonneg a)
  split_ifs with hdrop
  · rw [mul_comm (littlestoneDim C : ℝ)]
    exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast dimDrop_le_littlestoneDim C B a) (hμ_nonneg a)
  · simp [show dimDrop C B a = 0 by omega]

/-- **Sharp Markov lower bound on positive-drop probability**: whenever
$\mathrm{Ldim}(\mathcal{C}) \ge 1$, $A \neq B$, and $d_{\mathcal{C}}(A, B) \ge 1 / 2$, one has
$\mathrm{posDropProb}\,\mathcal{C}\,\mu\,A\,B \ge \frac{1}{2\,\mathrm{Ldim}(\mathcal{C})}$. -/
theorem one_div_two_mul_littlestoneDim_le_posDropProb {X : Type*} [Fintype X]
    {C : Set (X → Bool)} {μ : X → ℝ} (hμ_nonneg : ∀ x : X, 0 ≤ μ x)
    (hdim : 1 ≤ littlestoneDim C) {A B : X → Bool} (hAB : A ≠ B)
    (hweight : (1 / 2 : ℝ) ≤ thicketWeight C μ A B) :
    1 / (2 * (littlestoneDim C : ℝ)) ≤ posDropProb C μ A B := by
  have hdim_pos : (0 : ℝ) < (littlestoneDim C : ℝ) := by exact_mod_cast hdim
  have hmarkov := thicketWeight_le_littlestoneDim_mul_posDropProb C hμ_nonneg hAB
  rw [div_le_iff₀ (by positivity)]; nlinarith

/-- When $\mathrm{Ldim}(\mathcal{C}) = 1$, $d_{\mathcal{C}}(A, B) \ge 1 / 2$ implies that the
positive-drop probability is at least $1 / 2$. -/
theorem half_le_posDropProb_of_littlestoneDim_eq_one {X : Type*} [Fintype X]
    {C : Set (X → Bool)} {μ : X → ℝ} (hμ_nonneg : ∀ x : X, 0 ≤ μ x)
    (hdim : littlestoneDim C = 1) {A B : X → Bool} (hAB : A ≠ B)
    (hweight : (1 / 2 : ℝ) ≤ thicketWeight C μ A B) :
    (1 / 2 : ℝ) ≤ posDropProb C μ A B := by
  simpa [hdim] using one_div_two_mul_littlestoneDim_le_posDropProb hμ_nonneg (by omega) hAB hweight

private def errataConceptA : Fin 4 → Bool := ![false, false, false, true]
private def errataConceptB : Fin 4 → Bool := ![false, false, true, false]
private def errataConcept01 : Fin 4 → Bool := ![false, true, false, false]
private def errataConcept10 : Fin 4 → Bool := ![true, false, false, false]
private def errataConcept11 : Fin 4 → Bool := ![true, true, false, false]

private def errataClass : Set (Fin 4 → Bool) :=
  {errataConceptA, errataConceptB, errataConcept01, errataConcept10, errataConcept11}

private noncomputable def errataMeasure : Fin 4 → ℝ := ![3 / 8, 3 / 8, 1 / 16, 3 / 16]

private lemma hasLittlestoneDimGe_errataSlice_two :
    HasLittlestoneDimGe (restrictPoint errataClass 3 false) 2 := by
  rw [hasLittlestoneDimGe_succ_iff]
  refine ⟨0, hasLittlestoneDimGe_succ_iff.mpr ⟨1, ?_, ?_⟩,
    hasLittlestoneDimGe_succ_iff.mpr ⟨1, ?_, ?_⟩⟩
  · exact hasLittlestoneDimGe_zero_iff.mpr
      ⟨errataConceptB, ⟨mem_restrictPoint_iff.mpr ⟨by simp [errataClass], rfl⟩, rfl⟩, rfl⟩
  · exact hasLittlestoneDimGe_zero_iff.mpr
      ⟨errataConcept01, ⟨mem_restrictPoint_iff.mpr ⟨by simp [errataClass], rfl⟩, rfl⟩, rfl⟩
  · exact hasLittlestoneDimGe_zero_iff.mpr
      ⟨errataConcept10, ⟨mem_restrictPoint_iff.mpr ⟨by simp [errataClass], rfl⟩, rfl⟩, rfl⟩
  · exact hasLittlestoneDimGe_zero_iff.mpr
      ⟨errataConcept11, ⟨mem_restrictPoint_iff.mpr ⟨by simp [errataClass], rfl⟩, rfl⟩, rfl⟩

private lemma littlestoneDim_errataClass : littlestoneDim errataClass = 2 := by
  have hbdd := bddAbove_hasLittlestoneDimGe_of_finite errataClass.toFinite
  have hne : errataClass.Nonempty := ⟨errataConceptA, by simp [errataClass]⟩
  have hge2 : 2 ≤ littlestoneDim errataClass := (le_littlestoneDim_iff hne hbdd).mpr
    (hasLittlestoneDimGe_errataSlice_two.mono_set (restrictPoint_subset _ _ _))
  have hnot3 : ¬ HasLittlestoneDimGe errataClass 3 := by
    rw [hasLittlestoneDimGe_def]; rintro ⟨T, hT⟩
    have hpow := two_pow_le_ncard_of_shatteredBy hT errataClass.toFinite
    have hncard : errataClass.ncard ≤ 5 := (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
      ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans
        (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans (by simp)) 1)) 1)) 1)
    omega
  exact le_antisymm ((littlestoneDim_le_iff hbdd).mpr hnot3) hge2

private lemma dimDrop_errataConceptB_two : dimDrop errataClass errataConceptB 2 = 2 := by
  have hsub : restrictPoint errataClass 2 true = {errataConceptB} := by
    ext h; simp only [mem_restrictPoint_iff, errataClass, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hEq ↦ by subst hEq; exact ⟨Or.inr (Or.inl rfl), rfl⟩⟩
    rintro ⟨rfl | rfl | rfl | rfl | rfl, h2⟩ <;> first | rfl | (revert h2; decide)
  have hnot1 : ¬ HasLittlestoneDimGe ({errataConceptB} : Set (Fin 4 → Bool)) 1 := by
    rw [hasLittlestoneDimGe_def]; rintro ⟨T, hT⟩
    have hcard := two_pow_le_ncard_of_shatteredBy hT (Set.finite_singleton errataConceptB)
    norm_num at hcard
  have hdim0 : littlestoneDim (restrictPoint errataClass 2 true) = 0 := by
    rw [hsub]
    exact Nat.eq_zero_of_le_zero ((littlestoneDim_le_iff
      (bddAbove_hasLittlestoneDimGe_of_finite (Set.finite_singleton errataConceptB))).mpr hnot1)
  have hb2 : errataConceptB 2 = true := rfl
  rw [dimDrop_def, littlestoneDim_errataClass, hb2, hdim0]

private lemma dimDrop_errataConceptB_three : dimDrop errataClass errataConceptB 3 = 0 := by
  have hbdd := bddAbove_hasLittlestoneDimGe_of_finite (restrictPoint errataClass 3 false).toFinite
  have hne : (restrictPoint errataClass 3 false).Nonempty :=
    ⟨errataConceptB, mem_restrictPoint_iff.mpr ⟨by simp [errataClass], rfl⟩⟩
  have hge2 : 2 ≤ littlestoneDim (restrictPoint errataClass 3 false) :=
    (le_littlestoneDim_iff hne hbdd).mpr hasLittlestoneDimGe_errataSlice_two
  have hle2 : littlestoneDim (restrictPoint errataClass 3 false) ≤ 2 :=
    (littlestoneDim_restrictPoint_le
      (bddAbove_hasLittlestoneDimGe_of_finite errataClass.toFinite) 3 false).trans
      littlestoneDim_errataClass.le
  have hb3 : errataConceptB 3 = false := rfl
  rw [dimDrop_def, littlestoneDim_errataClass, hb3]; omega

private lemma ncard_triple_le {α : Type*} (a b c : α) : ({a, b, c} : Set α).ncard ≤ 3 :=
  (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
    ((Set.ncard_insert_le _ _).trans (by simp)) 1)

private lemma ncard_pair_le {α : Type*} (a b : α) : ({a, b} : Set α).ncard ≤ 2 :=
  (Set.ncard_insert_le _ _).trans (by simp)

private lemma dimDrop_errata_pos_at_zero_one (H : Fin 4 → Bool)
    (i : Fin 4) (hi : i = 0 ∨ i = 1) : 1 ≤ dimDrop errataClass H i := by
  have hnot2 : ¬ HasLittlestoneDimGe (restrictPoint errataClass i (H i)) 2 := by
    rw [hasLittlestoneDimGe_def]; rintro ⟨T, hT⟩
    have hpow := two_pow_le_ncard_of_shatteredBy hT (restrictPoint errataClass i (H i)).toFinite
    have hcard_le : (restrictPoint errataClass i (H i)).ncard ≤ 3 := by
      cases hHi : H i <;> rcases hi with rfl | rfl
      · refine (Set.ncard_le_ncard (t := {errataConceptA, errataConceptB, errataConcept01})
          ?_ (by simp)).trans (ncard_triple_le _ _ _)
        intro x hx; rw [mem_restrictPoint_iff] at hx
        rcases hx with ⟨rfl | rfl | rfl | rfl | rfl, hx⟩ <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
            (revert hx; decide)
      · refine (Set.ncard_le_ncard (t := {errataConceptA, errataConceptB, errataConcept10})
          ?_ (by simp)).trans (ncard_triple_le _ _ _)
        intro x hx; rw [mem_restrictPoint_iff] at hx
        rcases hx with ⟨rfl | rfl | rfl | rfl | rfl, hx⟩ <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
            (revert hx; decide)
      · refine (Set.ncard_le_ncard (t := {errataConcept10, errataConcept11})
          ?_ (by simp)).trans ((ncard_pair_le _ _).trans (by omega))
        intro x hx; rw [mem_restrictPoint_iff] at hx
        rcases hx with ⟨rfl | rfl | rfl | rfl | rfl, hx⟩ <;>
          first | exact Or.inl rfl | exact Or.inr rfl | (revert hx; decide)
      · refine (Set.ncard_le_ncard (t := {errataConcept01, errataConcept11})
          ?_ (by simp)).trans ((ncard_pair_le _ _).trans (by omega))
        intro x hx; rw [mem_restrictPoint_iff] at hx
        rcases hx with ⟨rfl | rfl | rfl | rfl | rfl, hx⟩ <;>
          first | exact Or.inl rfl | exact Or.inr rfl | (revert hx; decide)
    omega
  have hle1 := (littlestoneDim_le_iff
    (bddAbove_hasLittlestoneDimGe_of_finite (restrictPoint errataClass i (H i)).toFinite)).mpr hnot2
  rw [dimDrop_def, littlestoneDim_errataClass]; omega

private lemma thicketWeight_errata_AB :
    thicketWeight errataClass errataMeasure errataConceptA errataConceptB = 1 / 2 := by
  have hsymm : conceptSymmDiffFinset errataConceptA errataConceptB = {2, 3} := by
    ext i; rw [mem_conceptSymmDiffFinset_iff]; fin_cases i <;> decide
  rw [thicketWeight_def, hsymm, Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), dimDrop_errataConceptB_two, dimDrop_errataConceptB_three]
  norm_num [errataMeasure]

private lemma posDropProb_errata_AB :
    posDropProb errataClass errataMeasure errataConceptA errataConceptB = 1 / 4 := by
  have hsymm : conceptSymmDiffFinset errataConceptA errataConceptB = {2, 3} := by
    ext i; rw [mem_conceptSymmDiffFinset_iff]; fin_cases i <;> decide
  rw [posDropProb_def, hsymm, Finset.sum_filter, Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), dimDrop_errataConceptB_two, dimDrop_errataConceptB_three]
  norm_num [errataMeasure]

/-- **Concrete counterexample on `Fin 4` to the positive-drop probability step in the proofs of
Theorems 2.10 and 3.1** (lines 242 and 270): there exist a 5-element concept class
$\mathcal{C} \subseteq \mathrm{Bool}^{\mathrm{Fin}\,4}$ with $\mathrm{Ldim}(\mathcal{C}) = 2$, a
strictly positive probability measure $\mu$ on $\mathrm{Fin}\,4$ ($\sum_x \mu(x) = 1$), and
distinct concepts $A, B \in \mathcal{C}$ with query rank $\ge 1 / 2$ and expected drop
$d_{\mathcal{C}}(A, B) = 1 / 2$, yet $\mathrm{posDropProb}\,\mathcal{C}\,\mu\,A\,B = 1 / 4 < 1 / 2$
(matching the sharp Markov lower bound $\frac{1}{2\,\mathrm{Ldim}(\mathcal{C})} = 1 / 4$). -/
theorem exists_littlestoneDim_two_posDropProb_lt_half :
    ∃ (C : Set (Fin 4 → Bool)) (μ : Fin 4 → ℝ) (A B : Fin 4 → Bool),
      littlestoneDim C = 2 ∧ (∀ x : Fin 4, 0 < μ x) ∧ (∑ x : Fin 4, μ x = 1) ∧
      A ∈ C ∧ B ∈ C ∧ A ≠ B ∧ ((1 / 2 : ℝ) : WithTop ℝ) ≤ queryRank C μ A ∧
      thicketWeight C μ A B = 1 / 2 ∧ posDropProb C μ A B = 1 / 4 ∧
      posDropProb C μ A B < 1 / 2 := by
  refine ⟨errataClass, errataMeasure, errataConceptA, errataConceptB,
    littlestoneDim_errataClass, fun x ↦ by fin_cases x <;> norm_num [errataMeasure],
    by simp [Fin.sum_univ_four, errataMeasure]; ring,
    by simp [errataClass], by simp [errataClass], by decide, ?_,
    thicketWeight_errata_AB, posDropProb_errata_AB, by rw [posDropProb_errata_AB]; norm_num⟩
  rw [le_queryRank_iff]
  rintro H (rfl | rfl | rfl | rfl | rfl) hne
  · exact absurd rfl hne
  · rw [thicketWeight_errata_AB]
  · have hsymm : conceptSymmDiffFinset errataConceptA errataConcept01 = {1, 3} := by
      ext i; rw [mem_conceptSymmDiffFinset_iff]; fin_cases i <;> decide
    rw [thicketWeight_def, hsymm, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    have h1 : (1 : ℝ) ≤ (dimDrop errataClass errataConcept01 1 : ℝ) := by
      exact_mod_cast dimDrop_errata_pos_at_zero_one errataConcept01 1 (Or.inr rfl)
    have h3 : (0 : ℝ) ≤ (dimDrop errataClass errataConcept01 3 : ℝ) := Nat.cast_nonneg _
    change (1 / 2 : ℝ) ≤ ((3 / 8 : ℝ) * _ + (3 / 16 : ℝ) * _) / (3 / 8 + 3 / 16)
    rw [le_div_iff₀ (by norm_num)]; linarith
  · have hsymm : conceptSymmDiffFinset errataConceptA errataConcept10 = {0, 3} := by
      ext i; rw [mem_conceptSymmDiffFinset_iff]; fin_cases i <;> decide
    rw [thicketWeight_def, hsymm, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    have h0 : (1 : ℝ) ≤ (dimDrop errataClass errataConcept10 0 : ℝ) := by
      exact_mod_cast dimDrop_errata_pos_at_zero_one errataConcept10 0 (Or.inl rfl)
    have h3 : (0 : ℝ) ≤ (dimDrop errataClass errataConcept10 3 : ℝ) := Nat.cast_nonneg _
    change (1 / 2 : ℝ) ≤ ((3 / 8 : ℝ) * _ + (3 / 16 : ℝ) * _) / (3 / 8 + 3 / 16)
    rw [le_div_iff₀ (by norm_num)]; linarith
  · have hsymm : conceptSymmDiffFinset errataConceptA errataConcept11 = {0, 1, 3} := by
      ext i; rw [mem_conceptSymmDiffFinset_iff]; fin_cases i <;> decide
    rw [thicketWeight_def, hsymm]
    simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
      Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3)]
    have h0 : (1 : ℝ) ≤ (dimDrop errataClass errataConcept11 0 : ℝ) := by
      exact_mod_cast dimDrop_errata_pos_at_zero_one errataConcept11 0 (Or.inl rfl)
    have h1 : (1 : ℝ) ≤ (dimDrop errataClass errataConcept11 1 : ℝ) := by
      exact_mod_cast dimDrop_errata_pos_at_zero_one errataConcept11 1 (Or.inr rfl)
    have h3 : (0 : ℝ) ≤ (dimDrop errataClass errataConcept11 3 : ℝ) := Nat.cast_nonneg _
    change (1 / 2 : ℝ) ≤ ((3 / 8 : ℝ) * _ + ((3 / 8 : ℝ) * _ + (3 / 16 : ℝ) * _)) /
      (3 / 8 + (3 / 8 + 3 / 16))
    rw [le_div_iff₀ (by norm_num)]; linarith

end Papers.arxiv_2310_04812
