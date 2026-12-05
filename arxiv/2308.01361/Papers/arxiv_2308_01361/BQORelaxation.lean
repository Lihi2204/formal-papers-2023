module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ramin Fakhimi, Hamidreza Validi,
Illya V. Hicks, Tamás Terlaky, Luis F. Zuluaga,
"On relaxations of the max k-cut problem formulations", arXiv:2308.01361 (v1),
https://arxiv.org/abs/2308.01361v1. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2308_01361.Defs

import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exactness of the Continuous Relaxation of the $\mathrm{BQO}$ Max $k$-Cut Formulation

Formalization of the multiaffine single-vertex rounding procedure of Carlson and Nemhauser (1966)
and the exactness of the continuous relaxation $\mathcal{R}_{\mathrm{BQO}}$ of the binary quadratic
optimization ($\mathrm{BQO}$) formulation of max $k$-cut from Section 2 of Fakhimi, Validi, Hicks,
Terlaky, and Zuluaga (`arXiv:2308.01361v1`), proved under standard Lean axioms.

Because a simple graph $G = (V, E)$ has no self-loops, holding all rows $x_u$ ($u \ne v_0$) fixed
renders the $\mathrm{BQO}$ objective affine-linear in the single vertex row $x_{v_0}$ over the
probability simplex $\Delta_k = \{r \in [0, 1]^k : \sum_{j=1}^k r_j = 1\}$. Replacing $x_{v_0}$ by
a maximizing standard-basis vector preserves membership in $\mathcal{R}_{\mathrm{BQO}}$, leaves all
other rows untouched, makes row $v_0$ binary, and never decreases the objective value. Iterating
across all vertices rounds any fractional point of $\mathcal{R}_{\mathrm{BQO}}$ to a binary
feasible solution in `bqoFeasible V k` without objective loss, establishing both directions of
optimality equivalence and equality of optimal objective values.

## Main declarations

- **Single-vertex multiaffine structure and rounding**: `bqoUpdateRow`, `bqoRowCoeff`,
  `bqoObj_bqoUpdateRow`, `bqoObj_bqoUpdateRow_sub_bqoObj`,
  `exists_stdBasis_bqoUpdateRow_bqoObj_ge`.
- **Carlson–Nemhauser rounding and optimality equivalence**:
  `exists_bqoFeasible_bqoObj_ge_of_mem_bqoRelaxation`,
  `exists_bqoFeasible_isMaxOn_and_bqoObj_eq_of_isMaxOn_bqoRelaxation`,
  `isMaxOn_bqoRelaxation_of_isMaxOn_bqoFeasible`, `isMaxOn_bqoRelaxation_iff_bqoFeasible`,
  `mem_bqoRelaxation_and_isMaxOn_of_mem_bqoFeasible`,
  `isGreatest_bqoObj_bqoRelaxation_iff_bqoFeasible`.
- **Nonemptiness, finiteness, boundedness, attainment, and `sSup` equality**:
  `range_partitionToBQO`, `bqoFeasible_finite`, `bqoFeasible_nonempty`, `bqoRelaxation_nonempty`,
  `bqoRelaxation_eq_empty_iff_bqoFeasible_eq_empty`,
  `bqoRelaxation_nonempty_iff_bqoFeasible_nonempty`, `bddAbove_image_bqoObj_bqoFeasible`,
  `bddAbove_image_bqoObj_bqoRelaxation`, `exists_isGreatest_bqoObj_bqoFeasible`,
  `exists_isGreatest_bqoObj_bqoRelaxation`, `exists_mem_bqoFeasible_isMaxOn`,
  `exists_mem_bqoRelaxation_isMaxOn`, `sSup_image_bqoObj_bqoFeasible_eq_bqoRelaxation`,
  `image_bqoObj_bqoFeasible_eq_range_maxKCutWeight`,
  `sSup_image_bqoObj_bqoRelaxation_eq_sSup_range_maxKCutWeight`.

## Source correspondence

- Section 2 (`article.tex`, lines 301–321):
  conversion of an optimal continuous solution of $\mathrm{BQO}$ into a binary optimal solution
  with the same objective value (line 313) and Theorem 1 (`\label{theorem: BQO vs its relxation}`,
  lines 317–319).
-/

@[expose] public section

namespace Papers.«arxiv_2308_01361»

namespace SimpleGraph.MaxKCut

/-! ### 1. Single-Vertex Row Updates and Multiaffine Structure of `bqoObj` -/

section RowUpdate
variable {V : Type*} {k : ℕ}

/-- Replaces row `v₀` of a decision table `x : V → Fin k → ℝ` by `r : Fin k → ℝ`, leaving all
other vertex rows unchanged. -/
noncomputable def bqoUpdateRow (x : V → Fin k → ℝ) (v₀ : V) (r : Fin k → ℝ) : V → Fin k → ℝ := by
  classical exact Function.update x v₀ r

@[simp, grind =] lemma bqoUpdateRow_same (x : V → Fin k → ℝ) (v₀ : V) (r : Fin k → ℝ) :
    bqoUpdateRow x v₀ r v₀ = r := by
  classical simp [bqoUpdateRow]

/-- Evaluating `bqoUpdateRow x v₀ r` at any vertex `v ≠ v₀` returns the original row `x v`. -/
lemma bqoUpdateRow_of_ne (x : V → Fin k → ℝ) {v v₀ : V} (r : Fin k → ℝ) (h : v ≠ v₀) :
    bqoUpdateRow x v₀ r v = x v := by
  classical simp [bqoUpdateRow, h]

@[simp, grind =] lemma bqoUpdateRow_self (x : V → Fin k → ℝ) (v₀ : V) :
    bqoUpdateRow x v₀ (x v₀) = x := by
  classical simp [bqoUpdateRow]

@[simp, grind =] lemma bqoUpdateRow_idem (x : V → Fin k → ℝ) (v₀ : V) (r₁ r₂ : Fin k → ℝ) :
    bqoUpdateRow (bqoUpdateRow x v₀ r₁) v₀ r₂ = bqoUpdateRow x v₀ r₂ := by
  classical simp [bqoUpdateRow]

/-- Updating row `v₀` of `x ∈ bqoRelaxation V k` by a vector `r` in the unit simplex preserves
membership in `bqoRelaxation V k`. -/
lemma bqoUpdateRow_mem_bqoRelaxation {x : V → Fin k → ℝ} (hx : x ∈ bqoRelaxation V k) (v₀ : V)
    {r : Fin k → ℝ} (hrIcc : ∀ j, r j ∈ Set.Icc (0 : ℝ) 1) (hrsum : ∑ j : Fin k, r j = 1) :
    bqoUpdateRow x v₀ r ∈ bqoRelaxation V k := by
  obtain ⟨hxIcc, hxsum⟩ := mem_bqoRelaxation_iff.mp hx
  rw [mem_bqoRelaxation_iff]
  refine ⟨fun v j ↦ ?_, fun v ↦ ?_⟩
  · by_cases hv : v = v₀
    · subst hv; rw [bqoUpdateRow_same]; exact hrIcc j
    · rw [bqoUpdateRow_of_ne x r hv]; exact hxIcc v j
  · by_cases hv : v = v₀
    · subst hv; rw [bqoUpdateRow_same]; exact hrsum
    · rw [bqoUpdateRow_of_ne x r hv]; exact hxsum v

end RowUpdate

/-- Linear sensitivity vector $c_j(x, v_0) = -\sum_{u : \{v_0, u\} \in E} w_{v_0 u} x_{uj}$ of
`bqoObj G w` with respect to row `v₀`. -/
noncomputable def bqoRowCoeff {V : Type*} [Fintype V] (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    {k : ℕ} (x : V → Fin k → ℝ) (v₀ : V) : Fin k → ℝ :=
  fun j ↦ -∑ u ∈ (Set.toFinite (Set.univ : Set {u : V // G.Adj v₀ u})).toFinset,
    w ⟨s(v₀, u.1), G.mem_edgeSet.mpr u.2⟩ * x u.1 j

lemma bqoRowCoeff_def {V : Type*} [Fintype V] (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    {k : ℕ} (x : V → Fin k → ℝ) (v₀ : V) :
    bqoRowCoeff G w x v₀ =
      fun j ↦ -∑ u ∈ (Set.toFinite (Set.univ : Set {u : V // G.Adj v₀ u})).toFinset,
        w ⟨s(v₀, u.1), G.mem_edgeSet.mpr u.2⟩ * x u.1 j := rfl

@[simp, grind =] lemma bqoRowCoeff_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : G.edgeSet → ℝ) {k : ℕ} (x : V → Fin k → ℝ) (v₀ : V) (j : Fin k) :
    bqoRowCoeff G w x v₀ j =
      -∑ u ∈ (Set.toFinite (Set.univ : Set {u : V // G.Adj v₀ u})).toFinset,
        w ⟨s(v₀, u.1), G.mem_edgeSet.mpr u.2⟩ * x u.1 j := rfl

@[simp, grind =] lemma bqoRowCoeff_bqoUpdateRow_same {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : G.edgeSet → ℝ) {k : ℕ} (x : V → Fin k → ℝ) (v₀ : V) (r : Fin k → ℝ) :
    bqoRowCoeff G w (bqoUpdateRow x v₀ r) v₀ = bqoRowCoeff G w x v₀ := by
  ext j
  simp only [bqoRowCoeff_apply, neg_inj]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [bqoUpdateRow_of_ne x r (G.ne_of_adj u.2.symm)]

/-- Because `G` is loopless, `bqoObj G w (bqoUpdateRow x v₀ r)` is affine-linear in the updated
row `r : Fin k → ℝ`. -/
theorem bqoObj_bqoUpdateRow {V : Type*} [Fintype V] (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    {k : ℕ} (x : V → Fin k → ℝ) (v₀ : V) (r : Fin k → ℝ) :
    bqoObj G w (bqoUpdateRow x v₀ r) =
      bqoObj G w (bqoUpdateRow x v₀ 0) + ∑ j : Fin k, r j * bqoRowCoeff G w x v₀ j := by
  classical
  let E : Finset G.edgeSet := (Set.toFinite (Set.univ : Set G.edgeSet)).toFinset
  let N : Finset {u : V // G.Adj v₀ u} :=
    (Set.toFinite (Set.univ : Set {u : V // G.Adj v₀ u})).toFinset
  suffices hdiff : bqoObj G w (bqoUpdateRow x v₀ r) - bqoObj G w (bqoUpdateRow x v₀ 0) =
      ∑ j : Fin k, r j * bqoRowCoeff G w x v₀ j by linarith
  rw [bqoObj_def, bqoObj_def, ← Finset.sum_sub_distrib]
  change (∑ e ∈ E, (w e * (1 - edgeInner (bqoUpdateRow x v₀ r) e.1) -
      w e * (1 - edgeInner (bqoUpdateRow x v₀ 0) e.1))) = _
  rw [← Finset.sum_filter_add_sum_filter_not E (fun e : G.edgeSet ↦ v₀ ∈ e.1)]
  have hnot : (∑ e ∈ E.filter (fun e : G.edgeSet ↦ v₀ ∉ e.1),
      (w e * (1 - edgeInner (bqoUpdateRow x v₀ r) e.1) -
        w e * (1 - edgeInner (bqoUpdateRow x v₀ 0) e.1))) = 0 := by
    refine Finset.sum_eq_zero fun ⟨p, hp⟩ hmem ↦ ?_
    have hv₀ : v₀ ∉ p := (Finset.mem_filter.mp hmem).2
    induction p using Sym2.ind with
    | _ a b =>
      have ha : a ≠ v₀ := fun h ↦ hv₀ (h ▸ Sym2.mem_mk_left a b)
      have hb : b ≠ v₀ := fun h ↦ hv₀ (h ▸ Sym2.mem_mk_right a b)
      simp only [edgeInner_mk, bqoUpdateRow_of_ne x r ha, bqoUpdateRow_of_ne x r hb,
        bqoUpdateRow_of_ne x (0 : Fin k → ℝ) ha, bqoUpdateRow_of_ne x (0 : Fin k → ℝ) hb, sub_self]
  rw [hnot, add_zero]
  have hbij : (∑ u ∈ N, (-∑ j : Fin k, r j * (w ⟨s(v₀, u.1), G.mem_edgeSet.mpr u.2⟩ * x u.1 j))) =
      ∑ e ∈ E.filter (fun e : G.edgeSet ↦ v₀ ∈ e.1),
        (w e * (1 - edgeInner (bqoUpdateRow x v₀ r) e.1) -
          w e * (1 - edgeInner (bqoUpdateRow x v₀ 0) e.1)) := by
    refine Finset.sum_bij
      (fun (u : {u : V // G.Adj v₀ u}) _ ↦ (⟨s(v₀, u.1), G.mem_edgeSet.mpr u.2⟩ : G.edgeSet))
      (fun u _ ↦ ?_) (fun u₁ _ u₂ _ heq ↦ ?_) (fun e hmem ↦ ?_) (fun u _ ↦ ?_)
    · exact Finset.mem_filter.mpr ⟨(Set.toFinite _).mem_toFinset.mpr (Set.mem_univ _),
        Sym2.mem_mk_left v₀ u.1⟩
    · rcases Sym2.eq_iff.mp (Subtype.ext_iff.mp heq) with ⟨-, h⟩ | ⟨h₁, h₂⟩
      · exact Subtype.ext h
      · exact Subtype.ext (h₂.trans h₁)
    · rcases e with ⟨p, hp⟩
      have hv₀ : v₀ ∈ p := (Finset.mem_filter.mp hmem).2
      induction p using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := G.mem_edgeSet.mp hp
        rcases Sym2.mem_iff.mp hv₀ with rfl | rfl
        · exact ⟨⟨b, hadj⟩, (Set.toFinite _).mem_toFinset.mpr (Set.mem_univ _), rfl⟩
        · exact ⟨⟨a, hadj.symm⟩, (Set.toFinite _).mem_toFinset.mpr (Set.mem_univ _),
            Subtype.ext Sym2.eq_swap⟩
    · have hne : u.1 ≠ v₀ := G.ne_of_adj u.2.symm
      simp only [edgeInner_mk, bqoUpdateRow_same, bqoUpdateRow_of_ne x r hne,
        bqoUpdateRow_of_ne x (0 : Fin k → ℝ) hne, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      rw [show w ⟨s(v₀, u.1), G.mem_edgeSet.mpr u.2⟩ * (1 - ∑ j : Fin k, r j * x u.1 j) -
          w ⟨s(v₀, u.1), G.mem_edgeSet.mpr u.2⟩ * (1 - 0) =
          -(w ⟨s(v₀, u.1), G.mem_edgeSet.mpr u.2⟩ * ∑ j : Fin k, r j * x u.1 j) by ring,
        Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← hbij]
  calc (∑ u ∈ N, -∑ j : Fin k, r j * (w ⟨s(v₀, u.1), G.mem_edgeSet.mpr u.2⟩ * x u.1 j))
    _ = ∑ j : Fin k, -∑ u ∈ N, r j * (w ⟨s(v₀, u.1), G.mem_edgeSet.mpr u.2⟩ * x u.1 j) := by
        simp only [← Finset.sum_neg_distrib]
        exact Finset.sum_comm
    _ = ∑ j : Fin k, r j * bqoRowCoeff G w x v₀ j :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [bqoRowCoeff_apply, ← Finset.mul_sum]; ring

/-- Updating row `v₀` of `x` to `r` changes `bqoObj G w` by the inner product of `r - x v₀` with
`bqoRowCoeff G w x v₀`. -/
theorem bqoObj_bqoUpdateRow_sub_bqoObj {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : G.edgeSet → ℝ) {k : ℕ} (x : V → Fin k → ℝ) (v₀ : V) (r : Fin k → ℝ) :
    bqoObj G w (bqoUpdateRow x v₀ r) - bqoObj G w x =
      ∑ j : Fin k, (r j - x v₀ j) * bqoRowCoeff G w x v₀ j := by
  have h1 := bqoObj_bqoUpdateRow G w x v₀ r
  have h2 := bqoObj_bqoUpdateRow G w x v₀ (x v₀)
  rw [bqoUpdateRow_self] at h2
  have hsub : (∑ j : Fin k, r j * bqoRowCoeff G w x v₀ j) -
      ∑ j : Fin k, x v₀ j * bqoRowCoeff G w x v₀ j =
      ∑ j : Fin k, (r j - x v₀ j) * bqoRowCoeff G w x v₀ j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Single-vertex Carlson–Nemhauser rounding step: for any `x ∈ bqoRelaxation V k` and vertex `v₀`,
replacing row `v₀` by a maximizing standard-basis vector yields a point in `bqoRelaxation V k`
that is binary at `v₀`, agrees with `x` off `v₀`, preserves binary rows, and does not decrease
`bqoObj G w`. -/
theorem exists_stdBasis_bqoUpdateRow_bqoObj_ge {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : G.edgeSet → ℝ) {k : ℕ} {x : V → Fin k → ℝ} (hx : x ∈ bqoRelaxation V k) (v₀ : V) :
    ∃ jStar : Fin k,
      let x' := bqoUpdateRow x v₀ (fun j ↦ if j = jStar then 1 else 0)
      x' ∈ bqoRelaxation V k ∧
        (∀ j, x' v₀ j = 0 ∨ x' v₀ j = 1) ∧
        (∀ u, u ≠ v₀ → x' u = x u) ∧
        (∀ u, (u = v₀ ∨ ∀ j, x u j = 0 ∨ x u j = 1) → ∀ j, x' u j = 0 ∨ x' u j = 1) ∧
        bqoObj G w x ≤ bqoObj G w x' := by
  obtain ⟨hxIcc, hxsum⟩ := mem_bqoRelaxation_iff.mp hx
  have hsum_v₀ : ∑ j : Fin k, x v₀ j = 1 := hxsum v₀
  have huniv : (Finset.univ : Finset (Fin k)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum_v₀
    norm_num at hsum_v₀
  obtain ⟨jStar, -, hjStar⟩ := Finset.exists_max_image Finset.univ (bqoRowCoeff G w x v₀) huniv
  refine ⟨jStar, ?_, ?_, fun u hu ↦ bqoUpdateRow_of_ne x _ hu, ?_, ?_⟩
  · exact bqoUpdateRow_mem_bqoRelaxation hx v₀
      (fun j ↦ by by_cases hj : j = jStar <;> simp [hj])
      (by simp)
  · intro j
    rw [bqoUpdateRow_same]
    by_cases hj : j = jStar <;> simp [hj]
  · intro u hu j
    rcases hu with rfl | hubin
    · rw [bqoUpdateRow_same]
      by_cases hj : j = jStar <;> simp [hj]
    · by_cases huv₀ : u = v₀
      · subst huv₀; rw [bqoUpdateRow_same]; by_cases hj : j = jStar <;> simp [hj]
      · rw [bqoUpdateRow_of_ne x _ huv₀]; exact hubin j
  · have hdiff := bqoObj_bqoUpdateRow_sub_bqoObj G w x v₀ (fun j ↦ if j = jStar then 1 else 0)
    have hle : ∑ j : Fin k, x v₀ j * bqoRowCoeff G w x v₀ j ≤ bqoRowCoeff G w x v₀ jStar := by
      calc ∑ j : Fin k, x v₀ j * bqoRowCoeff G w x v₀ j
        _ ≤ ∑ j : Fin k, x v₀ j * bqoRowCoeff G w x v₀ jStar :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hjStar j (Finset.mem_univ j)) (hxIcc v₀ j).1
        _ = (∑ j : Fin k, x v₀ j) * bqoRowCoeff G w x v₀ jStar := (Finset.sum_mul _ _ _).symm
        _ = bqoRowCoeff G w x v₀ jStar := by rw [hsum_v₀, one_mul]
    have hbasis : (∑ j : Fin k, (if j = jStar then (1 : ℝ) else 0) * bqoRowCoeff G w x v₀ j) =
        bqoRowCoeff G w x v₀ jStar := by simp
    have hsplit : (∑ j : Fin k,
        ((if j = jStar then (1 : ℝ) else 0) - x v₀ j) * bqoRowCoeff G w x v₀ j) =
        (∑ j : Fin k, (if j = jStar then (1 : ℝ) else 0) * bqoRowCoeff G w x v₀ j) -
          ∑ j : Fin k, x v₀ j * bqoRowCoeff G w x v₀ j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith

/-! ### 2. Carlson–Nemhauser Rounding and Optimality Equivalence -/

/-- Every fractional solution `x ∈ bqoRelaxation V k` can be rounded to a binary feasible solution
`xBin ∈ bqoFeasible V k` with `bqoObj G w x ≤ bqoObj G w xBin`. -/
theorem exists_bqoFeasible_bqoObj_ge_of_mem_bqoRelaxation {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) {k : ℕ} {x : V → Fin k → ℝ}
    (hx : x ∈ bqoRelaxation V k) :
    ∃ xBin ∈ bqoFeasible V k, bqoObj G w x ≤ bqoObj G w xBin := by
  classical
  have hind : ∀ (S : Finset V) {z : V → Fin k → ℝ}, z ∈ bqoRelaxation V k →
      ∃ y ∈ bqoRelaxation V k, (∀ v ∈ S, ∀ j, y v j = 0 ∨ y v j = 1) ∧
        bqoObj G w z ≤ bqoObj G w y := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro z hz
      exact ⟨z, hz, fun _ hv ↦ False.elim (Finset.notMem_empty _ hv), le_rfl⟩
    | insert v₀ S hv₀ ih =>
      intro z hz
      obtain ⟨y₁, hy₁, hy₁bin, hy₁le⟩ := ih hz
      obtain ⟨jStar, hy₂, -, -, hy₂pres, hy₂le⟩ :=
        exists_stdBasis_bqoUpdateRow_bqoObj_ge G w hy₁ v₀
      refine ⟨bqoUpdateRow y₁ v₀ (fun j ↦ if j = jStar then 1 else 0), hy₂, fun v hv ↦ ?_,
        hy₁le.trans hy₂le⟩
      rcases Finset.mem_insert.mp hv with rfl | hvS
      · exact hy₂pres v (Or.inl rfl)
      · exact hy₂pres v (Or.inr (hy₁bin v hvS))
  obtain ⟨xBin, hxBinRel, hxBin01, hle⟩ := hind Finset.univ hx
  exact ⟨xBin, mem_bqoFeasible_iff.mpr ⟨fun v ↦ hxBin01 v (Finset.mem_univ v),
    (mem_bqoRelaxation_iff.mp hxBinRel).2⟩, hle⟩

/-- Any optimal solution `x` of the continuous relaxation `bqoRelaxation V k` can be converted into
a binary feasible solution `xBin ∈ bqoFeasible V k` that is optimal on both `bqoFeasible V k` and
`bqoRelaxation V k` and attains the exact same objective value. -/
theorem exists_bqoFeasible_isMaxOn_and_bqoObj_eq_of_isMaxOn_bqoRelaxation {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) {k : ℕ} {x : V → Fin k → ℝ}
    (hx : x ∈ bqoRelaxation V k) (hopt : IsMaxOn (bqoObj G w) (bqoRelaxation V k) x) :
    ∃ xBin ∈ bqoFeasible V k, IsMaxOn (bqoObj G w) (bqoFeasible V k) xBin ∧
      IsMaxOn (bqoObj G w) (bqoRelaxation V k) xBin ∧ bqoObj G w xBin = bqoObj G w x := by
  obtain ⟨xBin, hxBin, hge⟩ := exists_bqoFeasible_bqoObj_ge_of_mem_bqoRelaxation G w hx
  have hxBinRel : xBin ∈ bqoRelaxation V k := bqoFeasible_subset_bqoRelaxation V k hxBin
  have hle : bqoObj G w xBin ≤ bqoObj G w x := hopt hxBinRel
  have heq : bqoObj G w xBin = bqoObj G w x := le_antisymm hle hge
  have hoptRel : IsMaxOn (bqoObj G w) (bqoRelaxation V k) xBin := fun y hy ↦ heq ▸ hopt hy
  exact ⟨xBin, hxBin, hoptRel.of_subset (bqoFeasible_subset_bqoRelaxation V k), hoptRel, heq⟩

/-- Any decision table `x` whose $\mathrm{BQO}$ objective dominates `bqoFeasible V k` also
dominates the continuous relaxation `bqoRelaxation V k`. -/
theorem isMaxOn_bqoRelaxation_of_isMaxOn_bqoFeasible {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) {k : ℕ} {x : V → Fin k → ℝ}
    (hopt : IsMaxOn (bqoObj G w) (bqoFeasible V k) x) :
    IsMaxOn (bqoObj G w) (bqoRelaxation V k) x := by
  intro y hy
  obtain ⟨yBin, hyBin, hle⟩ := exists_bqoFeasible_bqoObj_ge_of_mem_bqoRelaxation G w hy
  exact hle.trans (hopt hyBin)

/-- Maximality of `bqoObj G w` at `x` over `bqoRelaxation V k` is equivalent to maximality over
`bqoFeasible V k`. -/
theorem isMaxOn_bqoRelaxation_iff_bqoFeasible {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) {k : ℕ} {x : V → Fin k → ℝ} :
    IsMaxOn (bqoObj G w) (bqoRelaxation V k) x ↔
      IsMaxOn (bqoObj G w) (bqoFeasible V k) x :=
  ⟨fun h ↦ h.of_subset (bqoFeasible_subset_bqoRelaxation V k),
    isMaxOn_bqoRelaxation_of_isMaxOn_bqoFeasible G w⟩

/-- Every feasible optimal solution of the binary $\mathrm{BQO}$ formulation is also feasible and
optimal for its continuous relaxation `bqoRelaxation V k`. -/
theorem mem_bqoRelaxation_and_isMaxOn_of_mem_bqoFeasible {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) {k : ℕ} {x : V → Fin k → ℝ}
    (hx : x ∈ bqoFeasible V k) (hopt : IsMaxOn (bqoObj G w) (bqoFeasible V k) x) :
    x ∈ bqoRelaxation V k ∧ IsMaxOn (bqoObj G w) (bqoRelaxation V k) x :=
  ⟨bqoFeasible_subset_bqoRelaxation V k hx, isMaxOn_bqoRelaxation_of_isMaxOn_bqoFeasible G w hopt⟩

/-- A real number `M` is the greatest objective value achieved on `bqoRelaxation V k` if and only
if it is the greatest objective value achieved on `bqoFeasible V k`. -/
theorem isGreatest_bqoObj_bqoRelaxation_iff_bqoFeasible {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) {k : ℕ} {M : ℝ} :
    IsGreatest (bqoObj G w '' bqoRelaxation V k) M ↔
      IsGreatest (bqoObj G w '' bqoFeasible V k) M := by
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hub⟩
    have hopt : IsMaxOn (bqoObj G w) (bqoRelaxation V k) x := fun y hy ↦ hub ⟨y, hy, rfl⟩
    obtain ⟨xBin, hxBin, hoptFeas, -, heq⟩ :=
      exists_bqoFeasible_isMaxOn_and_bqoObj_eq_of_isMaxOn_bqoRelaxation G w hx hopt
    exact ⟨⟨xBin, hxBin, heq⟩, by rintro _ ⟨y, hy, rfl⟩; exact heq ▸ hoptFeas hy⟩
  · rintro ⟨⟨x, hx, rfl⟩, hub⟩
    have hoptFeas : IsMaxOn (bqoObj G w) (bqoFeasible V k) x := fun y hy ↦ hub ⟨y, hy, rfl⟩
    have hoptRel : IsMaxOn (bqoObj G w) (bqoRelaxation V k) x :=
      isMaxOn_bqoRelaxation_of_isMaxOn_bqoFeasible G w hoptFeas
    exact ⟨⟨x, bqoFeasible_subset_bqoRelaxation V k hx, rfl⟩,
      by rintro _ ⟨y, hy, rfl⟩; exact hoptRel hy⟩

/-! ### 3. Nonemptiness, Finiteness, Boundedness, Attainment, and `sSup` Equality -/

@[simp] theorem range_partitionToBQO (V : Type*) (k : ℕ) :
    Set.range (partitionToBQO (V := V) (k := k)) = bqoFeasible V k := by
  ext x
  exact ⟨by rintro ⟨c, rfl⟩; exact partitionToBQO_mem_bqoFeasible c,
    exists_partitionToBQO_eq_of_mem_bqoFeasible⟩

/-- On a finite vertex set `V`, the binary feasible set `bqoFeasible V k` is finite. -/
theorem bqoFeasible_finite (V : Type*) [Finite V] (k : ℕ) : (bqoFeasible V k).Finite := by
  rw [← range_partitionToBQO]
  exact Set.finite_range _

/-- When `1 ≤ k`, `bqoFeasible V k` is nonempty. -/
theorem bqoFeasible_nonempty (V : Type*) {k : ℕ} (hk : 1 ≤ k) : (bqoFeasible V k).Nonempty :=
  ⟨partitionToBQO fun _ ↦ ⟨0, hk⟩, partitionToBQO_mem_bqoFeasible _⟩

/-- When `1 ≤ k`, the continuous relaxation `bqoRelaxation V k` is nonempty. -/
theorem bqoRelaxation_nonempty (V : Type*) {k : ℕ} (hk : 1 ≤ k) :
    (bqoRelaxation V k).Nonempty :=
  (bqoFeasible_nonempty V hk).mono (bqoFeasible_subset_bqoRelaxation V k)

/-- `bqoRelaxation V k` is empty if and only if `bqoFeasible V k` is empty. -/
theorem bqoRelaxation_eq_empty_iff_bqoFeasible_eq_empty (V : Type*) (k : ℕ) :
    bqoRelaxation V k = ∅ ↔ bqoFeasible V k = ∅ := by
  refine ⟨fun h ↦ Set.eq_empty_of_subset (bqoFeasible_subset_bqoRelaxation V k) h, fun h ↦ ?_⟩
  rw [Set.eq_empty_iff_forall_notMem] at h ⊢
  intro x hx
  rcases isEmpty_or_nonempty V with hV | hne
  · exact h x (mem_bqoFeasible_iff.mpr ⟨fun v ↦ hV.elim v, fun v ↦ hV.elim v⟩)
  · obtain ⟨v₀⟩ := hne
    have hsum : ∑ j : Fin k, x v₀ j = 1 := (mem_bqoRelaxation_iff.mp hx).2 v₀
    have huniv : (Finset.univ : Finset (Fin k)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum
      norm_num at hsum
    obtain ⟨j₀, -⟩ := huniv
    exact h (partitionToBQO fun _ ↦ j₀) (partitionToBQO_mem_bqoFeasible _)

/-- `bqoRelaxation V k` is nonempty if and only if `bqoFeasible V k` is nonempty. -/
theorem bqoRelaxation_nonempty_iff_bqoFeasible_nonempty (V : Type*) (k : ℕ) :
    (bqoRelaxation V k).Nonempty ↔ (bqoFeasible V k).Nonempty := by
  simp only [Set.nonempty_iff_ne_empty, ne_eq, bqoRelaxation_eq_empty_iff_bqoFeasible_eq_empty]

/-- For any finite graph `G`, edge weights `w`, and `k : ℕ`, the set of $\mathrm{BQO}$ objective
values on `bqoFeasible V k` is bounded above. -/
theorem bddAbove_image_bqoObj_bqoFeasible {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) (k : ℕ) :
    BddAbove (bqoObj G w '' bqoFeasible V k) :=
  ((bqoFeasible_finite V k).image (bqoObj G w)).bddAbove

/-- For any finite graph `G`, edge weights `w`, and `k : ℕ`, the set of $\mathrm{BQO}$ objective
values on `bqoRelaxation V k` is bounded above. -/
theorem bddAbove_image_bqoObj_bqoRelaxation {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) (k : ℕ) :
    BddAbove (bqoObj G w '' bqoRelaxation V k) := by
  obtain ⟨B, hB⟩ := bddAbove_image_bqoObj_bqoFeasible G w k
  refine ⟨B, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨xBin, hxBin, hle⟩ := exists_bqoFeasible_bqoObj_ge_of_mem_bqoRelaxation G w hx
  exact hle.trans (hB ⟨xBin, hxBin, rfl⟩)

/-- When `1 ≤ k`, `bqoObj G w` attains a greatest value on `bqoFeasible V k`. -/
theorem exists_isGreatest_bqoObj_bqoFeasible {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ M : ℝ, IsGreatest (bqoObj G w '' bqoFeasible V k) M :=
  ⟨sSup (bqoObj G w '' bqoFeasible V k),
    ((bqoFeasible_nonempty V hk).image (bqoObj G w)).isGreatest_csSup
      ((bqoFeasible_finite V k).image (bqoObj G w))⟩

/-- When `1 ≤ k`, `bqoObj G w` attains a greatest value on `bqoRelaxation V k`. -/
theorem exists_isGreatest_bqoObj_bqoRelaxation {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ M : ℝ, IsGreatest (bqoObj G w '' bqoRelaxation V k) M := by
  obtain ⟨M, hM⟩ := exists_isGreatest_bqoObj_bqoFeasible G w hk
  exact ⟨M, (isGreatest_bqoObj_bqoRelaxation_iff_bqoFeasible G w).mpr hM⟩

/-- When `1 ≤ k`, there exists a binary feasible solution maximizing `bqoObj G w` on
`bqoFeasible V k`. -/
theorem exists_mem_bqoFeasible_isMaxOn {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ x ∈ bqoFeasible V k, IsMaxOn (bqoObj G w) (bqoFeasible V k) x := by
  obtain ⟨_, ⟨x, hx, rfl⟩, hub⟩ := exists_isGreatest_bqoObj_bqoFeasible G w hk
  exact ⟨x, hx, fun y hy ↦ hub ⟨y, hy, rfl⟩⟩

/-- When `1 ≤ k`, there exists a point in `bqoRelaxation V k` maximizing `bqoObj G w` on
`bqoRelaxation V k`. -/
theorem exists_mem_bqoRelaxation_isMaxOn {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ x ∈ bqoRelaxation V k, IsMaxOn (bqoObj G w) (bqoRelaxation V k) x := by
  obtain ⟨_, ⟨x, hx, rfl⟩, hub⟩ := exists_isGreatest_bqoObj_bqoRelaxation G w hk
  exact ⟨x, hx, fun y hy ↦ hub ⟨y, hy, rfl⟩⟩

/-- For all `k : ℕ`, the supremum of `bqoObj G w` over `bqoFeasible V k` equals its supremum over
the continuous relaxation `bqoRelaxation V k`. -/
theorem sSup_image_bqoObj_bqoFeasible_eq_bqoRelaxation {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) (k : ℕ) :
    sSup (bqoObj G w '' bqoFeasible V k) = sSup (bqoObj G w '' bqoRelaxation V k) := by
  rcases (bqoFeasible V k).eq_empty_or_nonempty with hemp | hne
  · have hempRel : bqoRelaxation V k = ∅ :=
      (bqoRelaxation_eq_empty_iff_bqoFeasible_eq_empty V k).mpr hemp
    rw [hemp, hempRel]
  · have hG : IsGreatest (bqoObj G w '' bqoFeasible V k) (sSup (bqoObj G w '' bqoFeasible V k)) :=
      (hne.image (bqoObj G w)).isGreatest_csSup ((bqoFeasible_finite V k).image (bqoObj G w))
    exact (((isGreatest_bqoObj_bqoRelaxation_iff_bqoFeasible G w).mpr hG).csSup_eq).symm

/-- The set of $\mathrm{BQO}$ objective values on `bqoFeasible V k` coincides with the range of
combinatorial cut weights `maxKCutWeight G w`. -/
theorem image_bqoObj_bqoFeasible_eq_range_maxKCutWeight {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) (k : ℕ) :
    bqoObj G w '' bqoFeasible V k = Set.range (maxKCutWeight G w (k := k)) := by
  rw [← range_partitionToBQO, ← Set.range_comp]
  ext val
  simp only [Set.mem_range, Function.comp_apply, bqoObj_partitionToBQO_eq_maxKCutWeight]

/-- For all `k : ℕ`, the supremum of `bqoObj G w` over `bqoRelaxation V k` equals the supremum of
combinatorial $k$-cut weights `maxKCutWeight G w`. -/
theorem sSup_image_bqoObj_bqoRelaxation_eq_sSup_range_maxKCutWeight {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) (k : ℕ) :
    sSup (bqoObj G w '' bqoRelaxation V k) = sSup (Set.range (maxKCutWeight G w (k := k))) := by
  rw [← sSup_image_bqoObj_bqoFeasible_eq_bqoRelaxation,
    image_bqoObj_bqoFeasible_eq_range_maxKCutWeight]

end SimpleGraph.MaxKCut

end Papers.«arxiv_2308_01361»
