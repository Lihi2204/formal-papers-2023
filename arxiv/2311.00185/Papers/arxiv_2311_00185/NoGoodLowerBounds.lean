module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gérard Cornuéjols, Yatharth Dubey,
   "Branch-and-Bound versus Lift-and-Project Relaxations in Combinatorial Optimization",
   arXiv:2311.00185, https://arxiv.org/abs/2311.00185, DOI:
   https://doi.org/10.1007/s10107-025-02248-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00185.LiftAndProject

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Polynomially Many No-Good Constraints and Limits of Branch-and-Bound

Formalizes Section 4 ("Polynomially Many No-Good Constraints") and Section 5 ("Limits of
Branch-and-Bound") from Gérard Cornuéjols and Yatharth Dubey, *"Branch-and-Bound versus
Lift-and-Project Relaxations in Combinatorial Optimization"* (`arXiv:2311.00185`), in Lean with
standard axioms.

## Main declarations

- **No-good polytopes**: `boolVec`, `noGoodMatrix`, `noGoodRhs`, `noGoodPolytope`,
  `mem_noGoodPolytope_iff`, and `mem_noGoodPolytope_inter_zeroOnePoints_iff`.
- **Polynomial-size branch-and-bound vs exponential lift-and-project on no-good constraints**:
  - `noGoodTree`, `noGoodTree_isSimple`, `noGoodTree_size_le`, `noGoodTree_hull_eq_integerHull`,
    `exists_noGood_bbTree_add_one`, `exists_noGood_bbTree`, and `no_bbTree_size_le_three_mul_empty`.
  - `noGood_singleton_mem_sheraliAdams`, `const_div_mem_sheraliAdams_noGood_zero`, and
    `noGood_sheraliAdams_ne_integerHull_of_card_one`.
  - `noGoodWitnessPoint`, `noGood_iteratedLiftAndProject_ne_integerHull_of_isolated`,
    `noGood_iteratedLiftAndProject_ne_integerHull_of_l1_isolated`, and `noGood_theorem`.
- **Limits of branch-and-bound against two-round lift-and-project**:
  `boundedLeafTrees`, `exists_polytope_lp_two_strictSubset_boundedLeafTrees`, and
  `exists_polytope_lp_two_unseparated_by_small_trees`.

## Source correspondence

- `main.tex`, Section 4 (, `lines 387–402`) and
  Section 5 (, `lines 442–459`).

## Formalization Notes

- In Section 4 (`line 392`),  states the branch-and-bound tree size bound
  $|\mathcal{T}| \le 3 n |S|$ for arbitrary $S \subseteq \{0, 1\}^n$. Since every branch-and-bound
  tree has at least one node (`BBTree.one_le_size`), $3 n |S| = 0$ cannot bound $|\mathcal{T}|$ when
  $S = \emptyset$ (`no_bbTree_size_le_three_mul_empty`) or $n = 0$; the pruned tree satisfies
  $|\mathcal{T}| \le 2 n |S| + 1$ unconditionally (`exists_noGood_bbTree_add_one`), and hence
  $|\mathcal{T}| \le 3 n |S|$ whenever $n \ge 1$ and $S \neq \emptyset$ (`exists_noGood_bbTree`).
- On `line 400`, the proof of  invokes Theorem 2
  at $t = 1$ on $S = \{0\}$, where $(P^J)_I = \{e_r\}$ has affine dimension $0$ rather than $1$
  (`noGoodPolytope_zero_slice_affineDim_eq_zero`); $L^{n-1}(P) \neq P_I$ is proved directly via
  `noGoodWitnessPoint` (`noGood_iteratedLiftAndProject_ne_integerHull_of_l1_isolated`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2311_00185

/-! ### Section 4: No-Good Constraints and Polytope Characterization -/
/-- Binary coordinate vector in `{0, 1}^n` associated with a Boolean assignment `s : n → Bool`. -/
def boolVec {n : Type*} (s : n → Bool) : n → ℝ := fun j ↦ if s j then 1 else 0
/-- Definitional equality for `boolVec`. -/
lemma boolVec_def {n : Type*} (s : n → Bool) : boolVec s = fun j ↦ if s j then 1 else 0 := rfl
/-- Coordinate evaluation of `boolVec`. -/
@[simp, grind =] lemma boolVec_apply {n : Type*} (s : n → Bool) (j : n) :
    boolVec s j = if s j then 1 else 0 := rfl
/-- Every `boolVec s` belongs to `zeroOnePoints n`. -/
lemma boolVec_mem_zeroOnePoints {n : Type*} (s : n → Bool) : boolVec s ∈ zeroOnePoints n := by
  rw [mem_zeroOnePoints_iff]; intro j; cases s j <;> simp
/-- Every `boolVec s` belongs to `unitCube n`. -/
lemma boolVec_mem_unitCube {n : Type*} (s : n → Bool) : boolVec s ∈ unitCube n :=
  zeroOnePoints_subset_unitCube n (boolVec_mem_zeroOnePoints s)
/-- `boolVec` is injective. -/
lemma boolVec_injective {n : Type*} : Function.Injective (boolVec (n := n)) := by
  intro s₁ s₂ h; funext j; have hj := congrFun h j
  cases hs₁ : s₁ j <;> cases hs₂ : s₂ j <;> simp [hs₁, hs₂] at hj <;> rfl
/-- Every vector in `zeroOnePoints n` has the form `boolVec s` for a Boolean assignment `s`. -/
lemma exists_boolVec_of_mem_zeroOnePoints {n : Type*} {x : n → ℝ} (hx : x ∈ zeroOnePoints n) :
    ∃ s : n → Bool, x = boolVec s := by
  classical
  refine ⟨fun j ↦ decide (x j = 1), funext fun j ↦ ?_⟩
  rcases mem_zeroOnePoints_iff.mp hx j with h0 | h1
  · simp [h0]
  · simp [h1]
/-- Constraint matrix of the no-good system for `S : Finset (n → Bool)`, with `(s, j)`-entry `-1`
when `s j = true` and `1` when `s j = false`. -/
def noGoodMatrix {n : Type*} (S : Finset (n → Bool)) : Matrix S n ℝ :=
  fun s j ↦ if s.1 j then -1 else 1
/-- Definitional equality for `noGoodMatrix`. -/
lemma noGoodMatrix_def {n : Type*} (S : Finset (n → Bool)) :
    noGoodMatrix S = fun s j ↦ if s.1 j then -1 else 1 := rfl
/-- Entrywise formula for `noGoodMatrix`. -/
@[simp, grind =] lemma noGoodMatrix_apply {n : Type*} (S : Finset (n → Bool)) (s : S) (j : n) :
    noGoodMatrix S s j = if s.1 j then -1 else 1 := rfl
/-- Right-hand side vector `1 / 2 - |{j | s j = true}|` for `noGoodMatrix S`. -/
noncomputable def noGoodRhs {n : Type*} [Fintype n] (S : Finset (n → Bool)) : S → ℝ :=
  fun s ↦ 1 / 2 - ((Finset.univ.filter fun j ↦ s.1 j = true).card : ℝ)
/-- Definitional equality for `noGoodRhs`. -/
lemma noGoodRhs_def {n : Type*} [Fintype n] (S : Finset (n → Bool)) :
    noGoodRhs S = fun s ↦ 1 / 2 - ((Finset.univ.filter fun j ↦ s.1 j = true).card : ℝ) := rfl
/-- Coordinate formula for `noGoodRhs`. -/
@[simp, grind =] lemma noGoodRhs_apply {n : Type*} [Fintype n] (S : Finset (n → Bool)) (s : S) :
    noGoodRhs S s = 1 / 2 - ((Finset.univ.filter fun j ↦ s.1 j = true).card : ℝ) := rfl
/-- The no-good polytope `P = {x ∈ [0, 1]^n | ∑_{s_j=0} x_j + ∑_{s_j=1} (1 - x_j) ≥ 1/2 ∀ s ∈ S}`
realized as `cubePolytope (noGoodMatrix S) (noGoodRhs S)`. -/
noncomputable def noGoodPolytope {n : Type*} [Fintype n] (S : Finset (n → Bool)) : Set (n → ℝ) :=
  cubePolytope (noGoodMatrix S) (noGoodRhs S)
/-- Definitional equality for `noGoodPolytope`. -/
lemma noGoodPolytope_def {n : Type*} [Fintype n] (S : Finset (n → Bool)) :
    noGoodPolytope S = cubePolytope (noGoodMatrix S) (noGoodRhs S) := rfl
/-- `noGoodPolytope S` is contained in `unitCube n`. -/
lemma noGoodPolytope_subset_unitCube {n : Type*} [Fintype n] (S : Finset (n → Bool)) :
    noGoodPolytope S ⊆ unitCube n := cubePolytope_subset_unitCube (noGoodMatrix S) (noGoodRhs S)
/-- `noGoodPolytope S` is convex. -/
lemma convex_noGoodPolytope {n : Type*} [Fintype n] (S : Finset (n → Bool)) :
    Convex ℝ (noGoodPolytope S) := convex_cubePolytope (noGoodMatrix S) (noGoodRhs S)
/-- `noGoodPolytope S` is a convex polytope. -/
theorem isPolytope_noGoodPolytope {n : Type*} [Fintype n] (S : Finset (n → Bool)) :
    Convex.IsPolytope (noGoodPolytope S) := isPolytope_cubePolytope (noGoodMatrix S) (noGoodRhs S)

private noncomputable def noGoodSum {n : Type*} [Fintype n] (s : n → Bool) (x : n → ℝ) : ℝ :=
  (∑ j ∈ Finset.univ.filter (fun j ↦ s j = false), x j) +
    ∑ j ∈ Finset.univ.filter (fun j ↦ s j = true), (1 - x j)

private lemma noGoodMatrix_mulVec_sub_rhs {n : Type*} [Fintype n] (S : Finset (n → Bool))
    (x : n → ℝ) (s : S) :
    (noGoodMatrix S *ᵥ x) s - noGoodRhs S s = noGoodSum s.1 x - 1 / 2 := by
  have hcard : (((Finset.univ.filter fun j : n ↦ s.1 j = true).card : ℝ)) =
      ∑ j : n, if s.1 j = true then (1 : ℝ) else 0 := by simp [Finset.sum_boole]
  simp only [Matrix.mulVec, dotProduct, noGoodMatrix_apply, noGoodRhs_apply, noGoodSum, hcard,
    Finset.sum_filter]
  have hsum : (∑ j : n, (if s.1 j = true then (-1 : ℝ) else 1) * x j) +
        (∑ j : n, if s.1 j = true then (1 : ℝ) else 0) =
      (∑ j : n, if s.1 j = false then x j else 0) +
        ∑ j : n, if s.1 j = true then 1 - x j else 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      cases s.1 j <;> { simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]; ring }
  linarith

/-- Membership in `noGoodPolytope S` matches the paper's defining linear inequalities
`∑_{j : s_j = 0} x_j + ∑_{j : s_j = 1} (1 - x_j) ≥ 1 / 2` for all `s ∈ S`. -/
@[simp, grind =] theorem mem_noGoodPolytope_iff {n : Type*} [Fintype n] {S : Finset (n → Bool)}
    {x : n → ℝ} :
    x ∈ noGoodPolytope S ↔ x ∈ unitCube n ∧ ∀ s ∈ S,
      (1 / 2 : ℝ) ≤ (∑ j ∈ Finset.univ.filter (fun j ↦ s j = false), x j) +
        ∑ j ∈ Finset.univ.filter (fun j ↦ s j = true), (1 - x j) := by
  rw [noGoodPolytope_def, mem_cubePolytope_iff]
  refine and_congr_right fun _ ↦ ⟨fun h s hs ↦ ?_, fun h ⟨s, hs⟩ ↦ ?_⟩
  · have hdiff := noGoodMatrix_mulVec_sub_rhs S x ⟨s, hs⟩
    have hle := h ⟨s, hs⟩
    dsimp only [noGoodSum] at hdiff; linarith
  · have hdiff := noGoodMatrix_mulVec_sub_rhs S x ⟨s, hs⟩
    have hle := h s hs
    dsimp only [noGoodSum] at hdiff; linarith

private lemma noGoodSum_term_nonneg {n : Type*} [Fintype n] (s : n → Bool) {x : n → ℝ}
    (hx : x ∈ unitCube n) :
    (∀ j ∈ Finset.univ.filter (fun j ↦ s j = false), 0 ≤ x j) ∧
      (∀ j ∈ Finset.univ.filter (fun j ↦ s j = true), 0 ≤ 1 - x j) :=
  ⟨fun j _ ↦ (mem_unitCube_iff.mp hx j).1,
   fun j _ ↦ sub_nonneg.mpr (mem_unitCube_iff.mp hx j).2⟩

private lemma noGoodSum_boolVec_self {n : Type*} [Fintype n] (s : n → Bool) :
    noGoodSum s (boolVec s) = 0 := by
  simp only [noGoodSum, boolVec_apply]
  have h0 : ∑ j ∈ Finset.univ.filter (fun j ↦ s j = false), (if s j then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
  have h1 : ∑ j ∈ Finset.univ.filter (fun j ↦ s j = true), (1 - if s j then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
  linarith

private lemma one_le_noGoodSum_of_zeroOne_ne {n : Type*} [Fintype n] {s : n → Bool} {x : n → ℝ}
    (hx : x ∈ zeroOnePoints n) (hne : x ≠ boolVec s) : 1 ≤ noGoodSum s x := by
  have hxCube : x ∈ unitCube n := zeroOnePoints_subset_unitCube n hx
  obtain ⟨hnn0, hnn1⟩ := noGoodSum_term_nonneg s hxCube
  have hex : ∃ j : n, x j ≠ boolVec s j := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  have hsum0 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ s j = false), x j := Finset.sum_nonneg hnn0
  have hsum1 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ s j = true), (1 - x j) :=
    Finset.sum_nonneg hnn1
  cases hs : s j₀
  · have hxj₀ : x j₀ = 1 :=
      (mem_zeroOnePoints_iff.mp hx j₀).resolve_left (by simpa [hs] using hj₀)
    have hle : x j₀ ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ s j = false), x j :=
      Finset.single_le_sum hnn0 (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hs⟩)
    dsimp only [noGoodSum]; linarith
  · have hxj₀ : x j₀ = 0 :=
      (mem_zeroOnePoints_iff.mp hx j₀).resolve_right (by simpa [hs] using hj₀)
    have hle : 1 - x j₀ ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ s j = true), (1 - x j) :=
      Finset.single_le_sum hnn1 (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hs⟩)
    dsimp only [noGoodSum]; linarith

/-- The binary vectors in `noGoodPolytope S` are precisely `{0, 1}^n \ boolVec '' S`. -/
theorem mem_noGoodPolytope_inter_zeroOnePoints_iff {n : Type*} [Fintype n]
    {S : Finset (n → Bool)} {x : n → ℝ} :
    x ∈ noGoodPolytope S ∩ zeroOnePoints n ↔ x ∈ zeroOnePoints n ∧ ∀ s ∈ S, x ≠ boolVec s := by
  refine ⟨fun ⟨hxP, hx01⟩ ↦ ⟨hx01, fun s hs heq ↦ ?_⟩, fun ⟨hx01, hne⟩ ↦ ⟨?_, hx01⟩⟩
  · subst heq
    have h12 := (mem_noGoodPolytope_iff.mp hxP).2 s hs
    have h0 := noGoodSum_boolVec_self s
    dsimp only [noGoodSum] at h0; linarith
  · rw [mem_noGoodPolytope_iff]
    refine ⟨zeroOnePoints_subset_unitCube n hx01, fun s hs ↦ ?_⟩
    have h1 := one_le_noGoodSum_of_zeroOne_ne hx01 (hne s hs)
    dsimp only [noGoodSum] at h1; linarith

/-- A binary assignment `boolVec s'` lies in `noGoodPolytope S` if and only if `s' ∉ S`. -/
lemma boolVec_mem_noGoodPolytope_iff {n : Type*} [Fintype n] {S : Finset (n → Bool)}
    {s' : n → Bool} : boolVec s' ∈ noGoodPolytope S ↔ s' ∉ S := by
  have hiff := mem_noGoodPolytope_inter_zeroOnePoints_iff (S := S) (x := boolVec s')
  simp only [Set.mem_inter_iff, boolVec_mem_zeroOnePoints, and_true, true_and,
    ne_eq, boolVec_injective.eq_iff] at hiff
  exact hiff.trans ⟨fun h hs ↦ h s' hs rfl, fun h s hs heq ↦ h (heq ▸ hs)⟩

/-- Every point of `integerHull (noGoodPolytope S)` satisfies the strengthened inequality
`1 ≤ ∑_{s_j=0} x_j + ∑_{s_j=1} (1 - x_j)` for every `s ∈ S`. -/
theorem one_le_noGoodSum_of_mem_integerHull {n : Type*} [Fintype n] {S : Finset (n → Bool)}
    {s : n → Bool} (hs : s ∈ S) {x : n → ℝ} (hx : x ∈ integerHull (noGoodPolytope S)) :
    1 ≤ (∑ j ∈ Finset.univ.filter (fun j ↦ s j = false), x j) +
      ∑ j ∈ Finset.univ.filter (fun j ↦ s j = true), (1 - x j) := by
  rw [integerHull_eq_convexHull_inter_zeroOnePoints (noGoodPolytope_subset_unitCube S)] at hx
  have hconv : Convex ℝ {z : n → ℝ | 1 ≤ noGoodSum s z} := by
    intro u hu v hv a b ha hb hab
    change 1 ≤ noGoodSum s (a • u + b • v)
    have hlin : noGoodSum s (a • u + b • v) = a * noGoodSum s u + b * noGoodSum s v := by
      simp only [noGoodSum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : ∑ j ∈ Finset.univ.filter (fun j ↦ s j = true), (1 - (a * u j + b * v j)) =
          ∑ j ∈ Finset.univ.filter (fun j ↦ s j = true),
            (a * (1 - u j) + b * (1 - v j)) :=
        Finset.sum_congr rfl fun j _ ↦ by linarith
      rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum]; ring
    rw [hlin]
    have hu' : 1 ≤ noGoodSum s u := hu
    have hv' : 1 ≤ noGoodSum s v := hv
    nlinarith
  exact convexHull_min (fun z hz ↦ one_le_noGoodSum_of_zeroOne_ne
    (mem_noGoodPolytope_inter_zeroOnePoints_iff.mp hz).1
    ((mem_noGoodPolytope_inter_zeroOnePoints_iff.mp hz).2 s hs)) hconv hx

/-! ### Section 4, Part 1: Polynomial-Size Branch-and-Bound Tree for No-Good Polytopes -/

/-- Branch-and-bound tree along variable list `ord` that prunes any branch whose active forbidden
set `S` becomes empty. -/
def noGoodTree {n : Type*} (ord : List n) (S : Finset (n → Bool)) : BBTree n :=
  match ord with
  | [] => .leaf
  | j :: rest =>
      if S.card = 0 then .leaf
      else .branch j (noGoodTree rest (S.filter fun s ↦ s j = false))
        (noGoodTree rest (S.filter fun s ↦ s j = true))

/-- On the empty variable list, `noGoodTree [] S = .leaf`. -/
@[simp] lemma noGoodTree_nil {n : Type*} (S : Finset (n → Bool)) :
    noGoodTree ([] : List n) S = .leaf := rfl

private lemma noGoodTree_isSimpleWith {n : Type*} (ord : List n) (forbidden : Set n)
    (S : Finset (n → Bool)) (hnd : ord.Nodup) (hdisj : ∀ j ∈ ord, j ∉ forbidden) :
    (noGoodTree ord S).IsSimpleWith forbidden := by
  induction ord generalizing forbidden S with
  | nil => exact trivial
  | cons j rest ih =>
    dsimp only [noGoodTree]
    split_ifs with h0
    · exact trivial
    · obtain ⟨hj_rest, hrest_nd⟩ := List.nodup_cons.mp hnd
      have hdisj' : ∀ k ∈ rest, k ∉ insert j forbidden := fun k hk hmem ↦
        (Set.mem_insert_iff.mp hmem).elim (fun hkj ↦ hj_rest (hkj ▸ hk))
          (hdisj k (List.mem_cons_of_mem j hk))
      exact ⟨hdisj j List.mem_cons_self, ih (insert j forbidden) _ hrest_nd hdisj',
        ih (insert j forbidden) _ hrest_nd hdisj'⟩

/-- Whenever `ord` has no duplicate variables, `noGoodTree ord S` is simple. -/
theorem noGoodTree_isSimple {n : Type*} {ord : List n} (hnd : ord.Nodup)
    (S : Finset (n → Bool)) : (noGoodTree ord S).IsSimple :=
  noGoodTree_isSimpleWith ord ∅ S hnd (by simp)

/-- Unconditional size bound `(noGoodTree ord S).size ≤ 2 * ord.length * S.card + 1`, valid for all
`S` including `S = ∅`. -/
theorem noGoodTree_size_le {n : Type*} (ord : List n) (S : Finset (n → Bool)) :
    (noGoodTree ord S).size ≤ 2 * ord.length * S.card + 1 := by
  induction ord generalizing S with
  | nil => simp
  | cons j rest ih =>
    dsimp only [noGoodTree]
    split_ifs with h0
    · simp
    · have hS_pos : 1 ≤ S.card := Nat.one_le_iff_ne_zero.mpr h0
      have hcard_sum : (S.filter fun s ↦ s j = false).card +
          (S.filter fun s ↦ s j = true).card = S.card := by
        classical
        rw [← Finset.card_union_of_disjoint
          (Finset.disjoint_filter.mpr fun s _ h1 h2 ↦ by simp_all)]
        congr 1; ext s; simp only [Finset.mem_union, Finset.mem_filter]; cases s j <;> simp
      have ih0 := ih (S.filter fun s ↦ s j = false)
      have ih1 := ih (S.filter fun s ↦ s j = true)
      simp only [BBTree.size_branch, List.length_cons]
      calc 1 + (noGoodTree rest (S.filter fun s ↦ s j = false)).size +
              (noGoodTree rest (S.filter fun s ↦ s j = true)).size
          ≤ 1 + (2 * rest.length * (S.filter fun s ↦ s j = false).card + 1) +
              (2 * rest.length * (S.filter fun s ↦ s j = true).card + 1) := by omega
        _ = 2 * rest.length * ((S.filter fun s ↦ s j = false).card +
              (S.filter fun s ↦ s j = true).card) + 3 := by ring
        _ = 2 * rest.length * S.card + 3 := by rw [hcard_sum]
        _ ≤ 2 * (rest.length + 1) * S.card + 1 := by nlinarith

private lemma noGoodTree_leaf_cases {n : Type*} (ord : List n) (S : Finset (n → Bool))
    {v : List Bool} (hv : v ∈ (noGoodTree ord S).leaves) :
    (∀ s ∈ S, boolVec s ∉ (noGoodTree ord S).constraintRegion v) ∨
      (∀ j ∈ ord, ∀ x ∈ (noGoodTree ord S).constraintRegion v, x j = 0 ∨ x j = 1) := by
  induction ord generalizing S v with
  | nil => exact Or.inr (by simp)
  | cons j rest ih =>
    dsimp only [noGoodTree] at hv ⊢
    split_ifs at hv ⊢ with h0
    · exact Or.inl fun s hs ↦ False.elim (Finset.notMem_empty s (Finset.card_eq_zero.mp h0 ▸ hs))
    · simp only [BBTree.leaves_branch, List.mem_append, List.mem_map] at hv
      rcases hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · rcases ih (S.filter fun s ↦ s j = false) hw with hleft | hright
        · refine Or.inl fun s hs hmem ↦ ?_
          rw [BBTree.constraintRegion_branch_false, Set.mem_inter_iff, Set.mem_ofPred_eq] at hmem
          have h0_eq : boolVec s j = 0 := hmem.1
          have hsj : s j = false := by cases hs' : s j <;> simp [hs'] at h0_eq; rfl
          exact hleft s (Finset.mem_filter.mpr ⟨hs, hsj⟩) hmem.2
        · refine Or.inr fun k hk x hx ↦ ?_
          rw [BBTree.constraintRegion_branch_false, Set.mem_inter_iff, Set.mem_ofPred_eq] at hx
          rcases List.mem_cons.mp hk with rfl | hk_rest
          · exact Or.inl hx.1
          · exact hright k hk_rest x hx.2
      · rcases ih (S.filter fun s ↦ s j = true) hw with hleft | hright
        · refine Or.inl fun s hs hmem ↦ ?_
          rw [BBTree.constraintRegion_branch_true, Set.mem_inter_iff, Set.mem_ofPred_eq] at hmem
          have h1_eq : boolVec s j = 1 := hmem.1
          have hsj : s j = true := by cases hs' : s j <;> simp [hs'] at h1_eq; rfl
          exact hleft s (Finset.mem_filter.mpr ⟨hs, hsj⟩) hmem.2
        · refine Or.inr fun k hk x hx ↦ ?_
          rw [BBTree.constraintRegion_branch_true, Set.mem_inter_iff, Set.mem_ofPred_eq] at hx
          rcases List.mem_cons.mp hk with rfl | hk_rest
          · exact Or.inr hx.1
          · exact hright k hk_rest x hx.2

/-- When `ord` lists all coordinates of `n`, `noGoodTree ord S` recovers the integer hull of
`noGoodPolytope S`. -/
theorem noGoodTree_hull_eq_integerHull {n : Type*} [Fintype n] {ord : List n}
    (hord : ∀ j : n, j ∈ ord) (S : Finset (n → Bool)) :
    (noGoodTree ord S).hull (noGoodPolytope S) = integerHull (noGoodPolytope S) := by
  refine (noGoodTree ord S).hull_eq_integerHull_of_leaves (noGoodPolytope_subset_unitCube S)
    fun v hv ↦ ?_
  rcases noGoodTree_leaf_cases ord S hv with hdisj | hfull
  · intro x hx
    have hxCube : x ∈ (noGoodTree ord S).atom (convexHull ℝ (zeroOnePoints n)) v := by
      rw [convexHull_zeroOnePoints n]
      exact ⟨noGoodPolytope_subset_unitCube S hx.1, hx.2⟩
    rw [(noGoodTree ord S).atom_convexHull_eq (zeroOnePoints_subset_unitCube n) v] at hxCube
    rw [integerHull_eq_convexHull_inter_zeroOnePoints (noGoodPolytope_subset_unitCube S)]
    refine convexHull_mono (fun z hz ↦ ?_) hxCube
    rw [mem_noGoodPolytope_inter_zeroOnePoints_iff]
    exact ⟨hz.1, fun s hs heq ↦ hdisj s hs (heq ▸ hz.2)⟩
  · intro x hx
    have hx01 : x ∈ zeroOnePoints n := mem_zeroOnePoints_iff.mpr fun j ↦ hfull j (hord j) x hx.2
    rw [integerHull_eq_convexHull_inter_zeroOnePoints (noGoodPolytope_subset_unitCube S)]
    exact subset_convexHull ℝ _ ⟨hx.1, hx01⟩

/-- Unconditional form of the no-good branch-and-bound upper bound: for every
`S : Finset (n → Bool)`, there exists a simple tree of size `≤ 2 * Fintype.card n * S.card + 1`
recovering `integerHull`. -/
theorem exists_noGood_bbTree_add_one {n : Type*} [Fintype n] (S : Finset (n → Bool)) :
    ∃ T : BBTree n, T.IsSimple ∧ T.size ≤ 2 * Fintype.card n * S.card + 1 ∧
      T.hull (noGoodPolytope S) = integerHull (noGoodPolytope S) := by
  let ord : List n := (Finset.univ : Finset n).toList
  refine ⟨noGoodTree ord S, noGoodTree_isSimple (Finset.nodup_toList _) S, ?_,
    noGoodTree_hull_eq_integerHull (fun j ↦ Finset.mem_toList.mpr (Finset.mem_univ j)) S⟩
  simpa [ord, Finset.length_toList, Finset.card_univ] using noGoodTree_size_le ord S

/-- **Branch-and-bound upper bound on no-good polytopes**: when `n` is nonempty and `S` is nonempty,
there exists a simple branch-and-bound tree `T` of size at most `3 * Fintype.card n * S.card` with
`T.hull (noGoodPolytope S) = integerHull (noGoodPolytope S)`. -/
theorem exists_noGood_bbTree {n : Type*} [Fintype n] [Nonempty n] {S : Finset (n → Bool)}
    (hS : S.Nonempty) :
    ∃ T : BBTree n, T.IsSimple ∧ T.size ≤ 3 * Fintype.card n * S.card ∧
      T.hull (noGoodPolytope S) = integerHull (noGoodPolytope S) := by
  obtain ⟨T, hsimp, hsize, hhull⟩ := exists_noGood_bbTree_add_one S
  have hprod : 1 ≤ Fintype.card n * S.card := Nat.mul_pos Fintype.card_pos (Finset.card_pos.mpr hS)
  exact ⟨T, hsimp, hsize.trans (by nlinarith), hhull⟩

/-- **Boundary sharpness at `S = ∅`**: no branch-and-bound tree can satisfy
`T.size ≤ 3 * Fintype.card n * (∅ : Finset (n → Bool)).card`, since every tree has `1 ≤ T.size`. -/
theorem no_bbTree_size_le_three_mul_empty {n : Type*} [Fintype n] (T : BBTree n) :
    ¬ (T.size ≤ 3 * Fintype.card n * (∅ : Finset (n → Bool)).card) := by
  have h1 := T.one_le_size; simp only [Finset.card_empty, mul_zero, Nat.le_zero]; omega

/-! ### Section 4, Part 2: Sherali–Adams Lower Bound on Singleton No-Good Polytopes -/

private def eval01 {n : Type*} (u : n → Bool) (U₁ U₂ : Finset n) : ℝ :=
  (∏ i ∈ U₁, boolVec u i) * ∏ j ∈ U₂, (1 - boolVec u j)

private lemma eval01_nonneg {n : Type*} (u : n → Bool) (U₁ U₂ : Finset n) :
    0 ≤ eval01 u U₁ U₂ :=
  mul_nonneg (Finset.prod_nonneg fun i _ ↦ (mem_unitCube_iff.mp (boolVec_mem_unitCube u) i).1)
    (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (mem_unitCube_iff.mp (boolVec_mem_unitCube u) j).2)

private lemma eval01_eq_zero_or_one {n : Type*} (u : n → Bool)
    (U₁ U₂ : Finset n) :
    eval01 u U₁ U₂ = if (∀ i ∈ U₁, u i = true) ∧ (∀ j ∈ U₂, u j = false) then 1 else 0 := by
  classical
  split_ifs with h
  · have p1 : (∏ i ∈ U₁, boolVec u i) = 1 := Finset.prod_eq_one fun i hi ↦ by simp [h.1 i hi]
    have p2 : (∏ j ∈ U₂, (1 - boolVec u j)) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by simp [h.2 j hj]
    rw [eval01, p1, p2, mul_one]
  · rw [not_and_or] at h
    rcases h with h1 | h2
    · push Not at h1; obtain ⟨i, hi, hui⟩ := h1
      have h0 : boolVec u i = 0 := by simp [Bool.eq_false_iff.mpr hui]
      rw [eval01, Finset.prod_eq_zero hi h0, zero_mul]
    · push Not at h2; obtain ⟨j, hj, huj⟩ := h2
      have huj' : u j = true := by cases h' : u j <;> simp_all
      have h0 : (1 : ℝ) - boolVec u j = 0 := by simp [huj']
      rw [eval01, Finset.prod_eq_zero (f := fun k ↦ 1 - boolVec u k) hj h0, mul_zero]

private lemma rltProd_boolVec {n : Type*} [DecidableEq n] (u : n → Bool) :
    ∀ (U₁ U₂ : Finset n), Disjoint U₁ U₂ →
      rltProd (fun I ↦ ∏ i ∈ I, boolVec u i) U₁ U₂ = eval01 u U₁ U₂ := by
  intro U₁ U₂; induction U₂ using Finset.induction_on with
  | empty => intro _; change ∑ T ∈ (∅ : Finset n).powerset, _ = _; simp [eval01]
  | insert w W hwW ih =>
    intro hdisj
    have hwU₁ : w ∉ U₁ := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self w W)
    change (∑ T ∈ (insert w W).powerset, (-1 : ℝ) ^ T.card * ∏ i ∈ U₁ ∪ T, boolVec u i) = _
    rw [Finset.sum_powerset_insert hwW]
    have hr0 : (∑ T ∈ W.powerset, (-1 : ℝ) ^ T.card * ∏ i ∈ U₁ ∪ T, boolVec u i) =
        rltProd (fun I ↦ ∏ i ∈ I, boolVec u i) U₁ W := rfl
    have hr1 : (∑ T ∈ W.powerset, (-1 : ℝ) ^ (insert w T).card *
          ∏ i ∈ U₁ ∪ insert w T, boolVec u i) =
        -(boolVec u w * rltProd (fun I ↦ ∏ i ∈ I, boolVec u i) U₁ W) := by
      change _ = -(boolVec u w * ∑ T ∈ W.powerset, _)
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hwT : w ∉ T := Finset.notMem_mono (Finset.mem_powerset.mp hT) hwW
      rw [Finset.card_insert_of_notMem hwT, pow_succ, Finset.union_insert,
        Finset.prod_insert (by simp [hwU₁, hwT])]; ring
    rw [hr0, hr1, ih (hdisj.mono_right (Finset.subset_insert w W))]
    simp only [eval01, Finset.prod_insert hwW]; ring

private lemma boolVec_idem {n : Type*} (u : n → Bool) (r : n) :
    boolVec u r * boolVec u r = boolVec u r := by cases u r <;> simp

private lemma prod_insert_boolVec {n : Type*} [DecidableEq n] (u : n → Bool) (r : n)
    (I : Finset n) :
    (∏ i ∈ insert r I, boolVec u i) = boolVec u r * ∏ i ∈ I, boolVec u i := by
  by_cases hr : r ∈ I
  · rw [Finset.insert_eq_of_mem hr, ← Finset.mul_prod_erase I _ hr, ← mul_assoc,
      boolVec_idem, Finset.mul_prod_erase I _ hr]
  · exact Finset.prod_insert hr

private lemma rowShift_noGood_boolVec {n : Type*} [Fintype n] [DecidableEq n] (s u : n → Bool)
    (hs : s ∈ ({s} : Finset (n → Bool))) (I : Finset n) :
    rowShift (noGoodMatrix {s} ⟨s, hs⟩) (noGoodRhs {s} ⟨s, hs⟩)
      (fun J ↦ ∏ i ∈ J, boolVec u i) I =
      (noGoodSum s (boolVec u) - 1 / 2) * ∏ i ∈ I, boolVec u i := by
  change (∑ r : n, noGoodMatrix {s} ⟨s, hs⟩ r * ∏ i ∈ insert r I, boolVec u i) -
      noGoodRhs {s} ⟨s, hs⟩ * (∏ i ∈ I, boolVec u i) = _
  simp_rw [prod_insert_boolVec]
  have hs_sum : (∑ r : n, noGoodMatrix {s} ⟨s, hs⟩ r * (boolVec u r * ∏ i ∈ I, boolVec u i)) =
      (noGoodMatrix {s} *ᵥ boolVec u) ⟨s, hs⟩ * ∏ i ∈ I, boolVec u i := by
    change _ = (∑ r : n, noGoodMatrix {s} ⟨s, hs⟩ r * boolVec u r) * _
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hs_sum, ← sub_mul, noGoodMatrix_mulVec_sub_rhs]

private lemma noGoodSum_boolVec_update {n : Type*} [Fintype n] [DecidableEq n] (s : n → Bool)
    (j : n) : noGoodSum s (boolVec (Function.update s j (!s j))) = 1 := by
  simp only [noGoodSum]
  by_cases hsj : s j = true
  · have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ s i = false),
        boolVec (Function.update s j (!s j)) i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hij : i ≠ j := by rintro rfl; have := (Finset.mem_filter.mp hi).2; simp_all
        simp [Function.update_of_ne hij, (Finset.mem_filter.mp hi).2]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i ↦ s i = true),
        (1 - boolVec (Function.update s j (!s j)) i) = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [hsj]
      · intro i hi hij; simp [Function.update_of_ne hij, (Finset.mem_filter.mp hi).2]
      · intro hj; exact False.elim (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsj⟩))
    linarith
  · have hsjf : s j = false := Bool.eq_false_iff.mpr hsj
    have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ s i = false),
        boolVec (Function.update s j (!s j)) i = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [hsjf]
      · intro i hi hij; simp [Function.update_of_ne hij, (Finset.mem_filter.mp hi).2]
      · intro hj; exact False.elim (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsjf⟩))
    have h1 : ∑ i ∈ Finset.univ.filter (fun i ↦ s i = true),
        (1 - boolVec (Function.update s j (!s j)) i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hij : i ≠ j := by rintro rfl; have := (Finset.mem_filter.mp hi).2; simp_all
        simp [Function.update_of_ne hij, (Finset.mem_filter.mp hi).2]
    linarith

private lemma rowShift_linear {n : Type*} [Fintype n] [DecidableEq n] (a : n → ℝ) (β c₀ c₁ : ℝ)
    (g₀ : Finset n → ℝ) (g : n → Finset n → ℝ) (I : Finset n) :
    rowShift a β (fun J ↦ c₀ * g₀ J + ∑ j : n, c₁ * g j J) I =
      c₀ * rowShift a β g₀ I + ∑ j : n, c₁ * rowShift a β (g j) I := by
  change (∑ r : n, a r * (c₀ * g₀ (insert r I) + ∑ j : n, c₁ * g j (insert r I))) -
      β * (c₀ * g₀ I + ∑ j : n, c₁ * g j I) =
    c₀ * ((∑ r : n, a r * g₀ (insert r I)) - β * g₀ I) +
      ∑ j : n, c₁ * ((∑ r : n, a r * g j (insert r I)) - β * g j I)
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  have h0 : (∑ r : n, a r * (c₀ * g₀ (insert r I))) = c₀ * ∑ r : n, a r * g₀ (insert r I) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h1 : (∑ r : n, ∑ j : n, a r * (c₁ * g j (insert r I))) =
      ∑ j : n, c₁ * ∑ r : n, a r * g j (insert r I) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ j : n, β * (c₁ * g j I)) = ∑ j : n, c₁ * (β * g j I) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h0, h1, h2]; ring

/-- **Laurent pseudo-moment witness on singleton no-good polytopes**: for `[Nonempty n]`, any
`s : n → Bool`, and any `t ≤ Fintype.card n`, the point placing `1 / (2 * |n| - t)` when
`s i = false` and `1 - 1 / (2 * |n| - t)` when `s i = true` belongs to
`sheraliAdams t (noGoodMatrix {s}) (noGoodRhs {s})`. -/
theorem noGood_singleton_mem_sheraliAdams {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (s : n → Bool) {t : ℕ} (ht : t ≤ Fintype.card n) :
    (fun i : n ↦ if s i then 1 - 1 / (2 * (Fintype.card n : ℝ) - t)
      else 1 / (2 * (Fintype.card n : ℝ) - t)) ∈
      sheraliAdams t (noGoodMatrix {s}) (noGoodRhs {s}) := by
  let D : ℝ := 2 * (Fintype.card n : ℝ) - t
  have hN_pos : 1 ≤ Fintype.card n := Fintype.card_pos
  have htR : (t : ℝ) ≤ Fintype.card n := by exact_mod_cast ht
  have hN_R : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast hN_pos
  have hD_pos : 0 < D := by dsimp [D]; linarith
  let w₀ : ℝ := ((Fintype.card n : ℝ) - t) / D
  let w₁ : ℝ := 1 / D
  have hw₀_nn : 0 ≤ w₀ := div_nonneg (by linarith) hD_pos.le
  have hw₁_nn : 0 ≤ w₁ := div_nonneg zero_le_one hD_pos.le
  let nbr (j : n) : n → Bool := Function.update s j (!s j)
  let y : Finset n → ℝ := fun I ↦
    w₀ * (∏ i ∈ I, boolVec s i) + ∑ j : n, w₁ * ∏ i ∈ I, boolVec (nbr j) i
  have hrlt_lin (c₀ c₁ : ℝ) (U₁ U₂ : Finset n) (hd : Disjoint U₁ U₂) :
      rltProd (fun I ↦ c₀ * (∏ i ∈ I, boolVec s i) +
        ∑ j : n, c₁ * ∏ i ∈ I, boolVec (nbr j) i) U₁ U₂ =
      c₀ * eval01 s U₁ U₂ + ∑ j : n, c₁ * eval01 (nbr j) U₁ U₂ := by
    rw [← rltProd_boolVec s U₁ U₂ hd]
    have hsum_swap : ∀ j : n, c₁ * eval01 (nbr j) U₁ U₂ =
        c₁ * rltProd (fun I ↦ ∏ i ∈ I, boolVec (nbr j) i) U₁ U₂ :=
      fun j ↦ by rw [rltProd_boolVec (nbr j) U₁ U₂ hd]
    simp_rw [hsum_swap]
    change (∑ T ∈ U₂.powerset, (-1 : ℝ) ^ T.card *
      (c₀ * (∏ i ∈ U₁ ∪ T, boolVec s i) + ∑ j : n, c₁ * ∏ i ∈ U₁ ∪ T, boolVec (nbr j) i)) =
      c₀ * (∑ T ∈ U₂.powerset, (-1 : ℝ) ^ T.card * ∏ i ∈ U₁ ∪ T, boolVec s i) +
        ∑ j : n, c₁ * ∑ T ∈ U₂.powerset, (-1 : ℝ) ^ T.card * ∏ i ∈ U₁ ∪ T, boolVec (nbr j) i
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [mem_sheraliAdams_iff]
  refine ⟨y, ⟨?_, fun U₁ U₂ hd _ ↦ ?_, fun ⟨s', hs'⟩ U₁ U₂ hd hc ↦ ?_⟩, fun i ↦ ?_⟩
  · simp only [y, Finset.prod_empty, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [w₀, w₁]
    rw [mul_one_div, ← add_div, div_eq_iff hD_pos.ne']; dsimp [D]; ring
  · rw [hrlt_lin w₀ w₁ U₁ U₂ hd]
    exact add_nonneg (mul_nonneg hw₀_nn (eval01_nonneg s U₁ U₂))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg hw₁_nn (eval01_nonneg (nbr j) U₁ U₂))
  · rcases (Finset.mem_singleton.mp hs').symm with rfl
    have hshift : rowShift (noGoodMatrix {s} ⟨s, hs'⟩) (noGoodRhs {s} ⟨s, hs'⟩) y =
        fun I ↦ (-(1 / 2) * w₀) * (∏ i ∈ I, boolVec s i) +
          ∑ j : n, ((1 / 2) * w₁) * ∏ i ∈ I, boolVec (nbr j) i := funext fun I ↦ by
      rw [rowShift_linear (noGoodMatrix {s} ⟨s, hs'⟩) (noGoodRhs {s} ⟨s, hs'⟩) w₀ w₁
          (fun J ↦ ∏ i ∈ J, boolVec s i) (fun j J ↦ ∏ i ∈ J, boolVec (nbr j) i) I,
        rowShift_noGood_boolVec, noGoodSum_boolVec_self]
      have hnbr : ∀ j : n, rowShift (noGoodMatrix {s} ⟨s, hs'⟩) (noGoodRhs {s} ⟨s, hs'⟩)
            (fun J ↦ ∏ i ∈ J, boolVec (nbr j) i) I =
          (1 / 2) * ∏ i ∈ I, boolVec (nbr j) i := fun j ↦ by
        rw [rowShift_noGood_boolVec, noGoodSum_boolVec_update]; ring
      simp_rw [hnbr]
      have hmul : ∀ j : n, w₁ * (1 / 2 * ∏ i ∈ I, boolVec (nbr j) i) =
          1 / 2 * w₁ * ∏ i ∈ I, boolVec (nbr j) i := fun _ ↦ by ring
      simp_rw [hmul]; ring
    change 0 ≤ rltProd (rowShift (noGoodMatrix {s} ⟨s, hs'⟩) (noGoodRhs {s} ⟨s, hs'⟩) y) U₁ U₂
    rw [hshift, hrlt_lin (-(1 / 2) * w₀) ((1 / 2) * w₁) U₁ U₂ hd, eval01_eq_zero_or_one s U₁ U₂]
    split_ifs with hag
    · have hcomp : ∀ j ∈ (U₁ ∪ U₂)ᶜ, eval01 (nbr j) U₁ U₂ = 1 := fun j hj ↦ by
        rw [Finset.mem_compl, Finset.mem_union, not_or] at hj
        rw [eval01_eq_zero_or_one]
        split_ifs with hag'
        · rfl
        · exact False.elim <| hag' ⟨fun i hi ↦ by
            have hij : i ≠ j := fun h ↦ hj.1 (h ▸ hi)
            simpa [nbr, Function.update_of_ne hij] using hag.1 i hi,
            fun i hi ↦ by
            have hij : i ≠ j := fun h ↦ hj.2 (h ▸ hi)
            simpa [nbr, Function.update_of_ne hij] using hag.2 i hi⟩
      have hsum_ge : (((Fintype.card n - t : ℕ) : ℝ)) * ((1 / 2) * w₁) ≤
          ∑ j : n, ((1 / 2) * w₁) * eval01 (nbr j) U₁ U₂ := by
        have hsub_sum : ∑ j ∈ (U₁ ∪ U₂)ᶜ, ((1 / 2) * w₁) * eval01 (nbr j) U₁ U₂ ≤
            ∑ j : n, ((1 / 2) * w₁) * eval01 (nbr j) U₁ U₂ :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦
            mul_nonneg (by positivity) (eval01_nonneg (nbr j) U₁ U₂)
        have heval_sub : ∑ j ∈ (U₁ ∪ U₂)ᶜ, ((1 / 2) * w₁) * eval01 (nbr j) U₁ U₂ =
            (((U₁ ∪ U₂)ᶜ.card : ℝ)) * ((1 / 2) * w₁) := by
          rw [Finset.sum_congr rfl (g := fun _ ↦ (1 / 2) * w₁) fun j hj ↦ by rw [hcomp j hj]; ring]
          simp [nsmul_eq_mul]
        have hcard_compl : Fintype.card n - t ≤ (U₁ ∪ U₂)ᶜ.card := by
          rw [Finset.card_compl]; omega
        have hcard_R : (((Fintype.card n - t : ℕ) : ℝ)) ≤ ((U₁ ∪ U₂)ᶜ.card : ℝ) := by
          exact_mod_cast hcard_compl
        exact (mul_le_mul_of_nonneg_right hcard_R (by positivity)).trans (heval_sub ▸ hsub_sum)
      rw [Nat.cast_sub ht] at hsum_ge
      have heq_cancel : -(1 / 2) * w₀ * 1 + ((Fintype.card n : ℝ) - t) * ((1 / 2) * w₁) = 0 := by
        dsimp [w₀, w₁]; ring
      linarith
    · simp only [mul_zero, zero_add]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (eval01_nonneg (nbr j) U₁ U₂)
  · dsimp only [y]
    simp_rw [Finset.prod_singleton]
    by_cases hsi : s i = true
    · have hsum_i : ∑ j : n, w₁ * boolVec (nbr j) i = ((Fintype.card n : ℝ) - 1) * w₁ := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ w₁ * boolVec (nbr j) i)
          (Finset.mem_univ i)
        have hi0 : w₁ * boolVec (nbr i) i = 0 := by simp [nbr, hsi]
        have her : ∑ j ∈ Finset.univ.erase i, w₁ * boolVec (nbr j) i =
            ((Finset.univ.erase i).card : ℝ) * w₁ := by
          rw [Finset.sum_congr rfl (g := fun _ ↦ w₁) fun j hj ↦ by
            have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
            simp [nbr, Function.update_of_ne hji, hsi]]
          simp [nsmul_eq_mul]
        have hcard_er : ((Finset.univ.erase i).card : ℝ) = (Fintype.card n : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Nat.cast_sub hN_pos]
          simp
        rw [← hsplit, hi0, zero_add, her, hcard_er]
      rw [hsum_i, show boolVec s i = 1 by simp [hsi], mul_one, ite_eq_left hsi]
      dsimp only [w₀, w₁]
      rw [mul_one_div, ← add_div, one_sub_div hD_pos.ne']
      congr 1; dsimp [D]; ring
    · have hsif : s i = false := Bool.eq_false_iff.mpr hsi
      have hsum_i : ∑ j : n, w₁ * boolVec (nbr j) i = w₁ := by
        rw [Finset.sum_eq_single i]
        · simp [nbr, hsif]
        · intro j _ hji; simp [nbr, Function.update_of_ne hji.symm, hsif]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      rw [hsum_i, show boolVec s i = 0 by simp [hsif], mul_zero, zero_add, ite_eq_right hsi]

/-- Specialization to `s = 0` (`fun _ ↦ false`): the constant vector `(1 / (2|n| - t)) • 1` belongs
to `sheraliAdams t` of `noGoodPolytope {fun _ ↦ false}` for every `t ≤ Fintype.card n`. -/
theorem const_div_mem_sheraliAdams_noGood_zero {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {t : ℕ} (ht : t ≤ Fintype.card n) :
    (fun _ : n ↦ 1 / (2 * (Fintype.card n : ℝ) - t)) ∈
      sheraliAdams t (noGoodMatrix {fun _ : n ↦ false}) (noGoodRhs {fun _ : n ↦ false}) := by
  simpa using noGood_singleton_mem_sheraliAdams (fun _ : n ↦ false) ht

private lemma noGoodSum_scaled_point {n : Type*} [Fintype n] (s : n → Bool) {D : ℝ} (_ : 0 < D) :
    noGoodSum s (fun i ↦ if s i then 1 - 1 / D else 1 / D) = (Fintype.card n : ℝ) / D := by
  simp only [noGoodSum, Finset.sum_filter]
  have hcomb : (∑ j : n, if s j = false then (if s j = true then 1 - 1 / D else 1 / D) else 0) +
        (∑ j : n, if s j = true then 1 - (if s j = true then 1 - 1 / D else 1 / D) else 0) =
      ∑ _ : n, (1 / D) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by cases s j <;> simp
  rw [hcomb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **Sherali–Adams lower bound on singleton no-good polytopes**: when `[Nonempty n]` and
`S.card = 1`, `sheraliAdams (Fintype.card n - 1) (noGoodMatrix S) (noGoodRhs S)` strictly contains
`integerHull (noGoodPolytope S)`. -/
theorem noGood_sheraliAdams_ne_integerHull_of_card_one {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {S : Finset (n → Bool)} (hS : S.card = 1) :
    sheraliAdams (Fintype.card n - 1) (noGoodMatrix S) (noGoodRhs S) ≠
      integerHull (noGoodPolytope S) := by
  obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hS
  intro heq
  have hN_pos : 1 ≤ Fintype.card n := Fintype.card_pos
  have hxInt := heq ▸ noGood_singleton_mem_sheraliAdams s (Nat.sub_le (Fintype.card n) 1)
  have hge1 := one_le_noGoodSum_of_mem_integerHull (Finset.mem_singleton_self s) hxInt
  change 1 ≤ noGoodSum s _ at hge1
  have hD_eq : 2 * (Fintype.card n : ℝ) - ((Fintype.card n - 1 : ℕ) : ℝ) =
      (Fintype.card n : ℝ) + 1 := by rw [Nat.cast_sub hN_pos]; push_cast; ring
  have hpos : 0 < (Fintype.card n : ℝ) + 1 := by positivity
  simp_rw [hD_eq] at hge1
  rw [noGoodSum_scaled_point s hpos, le_div_iff₀ hpos] at hge1
  linarith

/-! ### Section 4, Part 3: Canonical Lift-and-Project Lower Bound under Isolated Vertices -/

/-- Fractional witness vector on active coordinates `F : Finset n` around `boolVec z`. -/
noncomputable def noGoodWitnessPoint {n : Type*} [DecidableEq n] (z : n → Bool)
    (F : Finset n) : n → ℝ :=
  fun i ↦ if i ∈ F then
    (if z i then 1 - 1 / ((F.card : ℝ) + 1) else 1 / ((F.card : ℝ) + 1))
  else boolVec z i

private lemma noGoodWitnessPoint_singleton_mem {n : Type*} [Fintype n] [DecidableEq n]
    (S : Finset (n → Bool)) (z : n → Bool) (j₀ : n) :
    noGoodWitnessPoint z {j₀} ∈ noGoodPolytope S := by
  rw [mem_noGoodPolytope_iff]
  have hxCube : noGoodWitnessPoint z {j₀} ∈ unitCube n := by
    rw [mem_unitCube_iff]; intro i
    simp only [noGoodWitnessPoint, Finset.mem_singleton, Finset.card_singleton, boolVec_apply]
    split_ifs <;> norm_num
  refine ⟨hxCube, fun s _ ↦ ?_⟩
  obtain ⟨hnn0, hnn1⟩ := noGoodSum_term_nonneg s hxCube
  have hsum0 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ s j = false),
      noGoodWitnessPoint z {j₀} j := Finset.sum_nonneg hnn0
  have hsum1 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ s j = true),
      (1 - noGoodWitnessPoint z {j₀} j) := Finset.sum_nonneg hnn1
  have hval : noGoodWitnessPoint z {j₀} j₀ = 1 / 2 := by
    simp only [noGoodWitnessPoint, Finset.mem_singleton, ↓reduceIte, Finset.card_singleton]
    cases z j₀ <;> norm_num
  cases hs : s j₀
  · have hle := Finset.single_le_sum hnn0 (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hs⟩)
    linarith
  · have hle := Finset.single_le_sum hnn1 (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hs⟩)
    linarith

private lemma noGoodWitnessPoint_conv_step {n : Type*} [DecidableEq n] (z : n → Bool)
    {F : Finset n} {i₀ : n} (hi₀ : i₀ ∈ F) :
    let c : ℝ := ((F.erase i₀).card : ℝ)
    ((c + 1) / (c + 2)) • noGoodWitnessPoint z (F.erase i₀) +
      (1 / (c + 2)) • boolVec (Function.update z i₀ (!z i₀)) = noGoodWitnessPoint z F := by
  have hcardF : (F.card : ℝ) + 1 = ((F.erase i₀).card : ℝ) + 2 := by
    exact_mod_cast congrArg (· + 1) (Finset.card_erase_add_one hi₀).symm
  ext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, noGoodWitnessPoint, hcardF]
  have hc1_ne : (((F.erase i₀).card : ℝ) + 1) ≠ 0 := by positivity
  have hc2_ne : (((F.erase i₀).card : ℝ) + 2) ≠ 0 := by positivity
  by_cases hki₀ : k = i₀
  · subst hki₀
    have hk_not : k ∉ F.erase k := Finset.notMem_erase k F
    simp only [hi₀, hk_not, ↓reduceIte, boolVec_apply, Function.update_self]
    cases z k
    · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]; ring
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, one_sub_div hc2_ne]; ring
  · by_cases hkF : k ∈ F
    · have hkEr : k ∈ F.erase i₀ := Finset.mem_erase.mpr ⟨hki₀, hkF⟩
      simp only [hkF, hkEr, ↓reduceIte, boolVec_apply, Function.update_of_ne hki₀]
      cases z k
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, div_mul_div_comm]
        exact (div_eq_div_iff (mul_ne_zero hc2_ne hc1_ne) hc2_ne).mpr (by ring)
      · simp only [↓reduceIte, mul_one, one_sub_div hc1_ne, one_sub_div hc2_ne, div_mul_div_comm,
          div_add_div _ _ (mul_ne_zero hc2_ne hc1_ne) hc2_ne]
        exact (div_eq_div_iff (mul_ne_zero (mul_ne_zero hc2_ne hc1_ne) hc2_ne) hc2_ne).mpr (by ring)
    · have hkEr : k ∉ F.erase i₀ := fun h ↦ hkF (Finset.erase_subset i₀ F h)
      simp only [hkF, hkEr, ↓reduceIte, boolVec_apply, Function.update_of_ne hki₀]
      cases z k
      · simp only [Bool.false_eq_true, ↓reduceIte]; ring
      · simp only [↓reduceIte, mul_one]
        rw [← add_div, add_assoc, one_add_one_eq_two, div_self hc2_ne]

/-- When no Hamming-distance-1 neighbor of `z` lies in `S`, `noGoodWitnessPoint z F` belongs to
`iteratedLiftAndProject m (noGoodPolytope S)` whenever `F.card = m + 1`. -/
theorem noGoodWitnessPoint_mem_iteratedLiftAndProject {n : Type*} [Fintype n] [DecidableEq n]
    {S : Finset (n → Bool)} {z : n → Bool} (hiso : ∀ j : n, Function.update z j (!z j) ∉ S) :
    ∀ (m : ℕ) (F : Finset n), F.card = m + 1 →
      noGoodWitnessPoint z F ∈ iteratedLiftAndProject m (noGoodPolytope S)
  | 0, F, hF => by
    obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp hF
    simpa using noGoodWitnessPoint_singleton_mem S z j₀
  | m + 1, F, hF => by
    let Q := iteratedLiftAndProject m (noGoodPolytope S)
    have hQ_conv : Convex ℝ Q := convex_iteratedLiftAndProject (Or.inr (convex_noGoodPolytope S))
    have hsub_box : noGoodPolytope S ⊆ Convex.piBox 0 1 :=
      unitCube_def n ▸ noGoodPolytope_subset_unitCube S
    have hw_mem (j : n) : boolVec (Function.update z j (!z j)) ∈ Q := by
      have hjP : boolVec (Function.update z j (!z j)) ∈ noGoodPolytope S :=
        boolVec_mem_noGoodPolytope_iff.mpr (hiso j)
      have hjInt : boolVec (Function.update z j (!z j)) ∈ integerHull (noGoodPolytope S) :=
        subset_convexHull ℝ _ ⟨hjP, zeroOnePoints_subset_intPoints n (boolVec_mem_zeroOnePoints _)⟩
      exact integerHull_subset_iteratedLiftAndProject hsub_box
        (Or.inr (convex_noGoodPolytope S)) hjInt
    have hmem_disj (i₀ : n) (hi₀ : i₀ ∈ F) :
        noGoodWitnessPoint z F ∈ convexHull ℝ ((Q ∩ {x | x i₀ = 0}) ∪ (Q ∩ {x | x i₀ = 1})) := by
      have hcardEr : (F.erase i₀).card = m + 1 := by
        have := Finset.card_erase_of_mem hi₀; omega
      have hx' : noGoodWitnessPoint z (F.erase i₀) ∈ Q :=
        noGoodWitnessPoint_mem_iteratedLiftAndProject hiso m (F.erase i₀) hcardEr
      let c : ℝ := ((F.erase i₀).card : ℝ)
      have ha : 0 ≤ (c + 1) / (c + 2) := by positivity
      have hb : 0 ≤ 1 / (c + 2) := by positivity
      have hab : (c + 1) / (c + 2) + 1 / (c + 2) = 1 := by
        have hc2 : c + 2 ≠ 0 := by positivity
        rw [← add_div, add_assoc, one_add_one_eq_two, div_self hc2]
      rw [← noGoodWitnessPoint_conv_step z hi₀]
      by_cases hzi₀ : z i₀ = true
      · refine convex_convexHull ℝ _ (subset_convexHull ℝ _ (Or.inr ⟨hx', ?_⟩))
          (subset_convexHull ℝ _ (Or.inl ⟨hw_mem i₀, ?_⟩)) ha hb hab
        · simp [noGoodWitnessPoint, hzi₀]
        · simp [Function.update_self, hzi₀]
      · have hzf : z i₀ = false := Bool.eq_false_iff.mpr hzi₀
        refine convex_convexHull ℝ _ (subset_convexHull ℝ _ (Or.inl ⟨hx', ?_⟩))
          (subset_convexHull ℝ _ (Or.inr ⟨hw_mem i₀, ?_⟩)) ha hb hab
        · simp [noGoodWitnessPoint, hzf]
        · simp [Function.update_self, hzf]
    rw [iteratedLiftAndProject_succ, mem_liftAndProject_iff]
    intro i₀
    by_cases hi₀ : i₀ ∈ F
    · exact hmem_disj i₀ hi₀
    · obtain ⟨j₁, hj₁⟩ : F.Nonempty := Finset.card_pos.mp (by omega)
      have hxQ : noGoodWitnessPoint z F ∈ Q :=
        convexHull_min (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
          hQ_conv (hmem_disj j₁ hj₁)
      cases hzi₀ : z i₀
      · exact subset_convexHull ℝ _ (Or.inl ⟨hxQ, by simp [noGoodWitnessPoint, hi₀, hzi₀]⟩)
      · exact subset_convexHull ℝ _ (Or.inr ⟨hxQ, by simp [noGoodWitnessPoint, hi₀, hzi₀]⟩)

/-- **Canonical lift-and-project lower bound on no-good polytopes**: if `z ∈ S` has no
Hamming-distance-1 neighbor in `S`, then `iteratedLiftAndProject (Fintype.card n - 1)
(noGoodPolytope S) ≠ integerHull (noGoodPolytope S)`. -/
theorem noGood_iteratedLiftAndProject_ne_integerHull_of_isolated {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] {S : Finset (n → Bool)} {z : n → Bool} (hz : z ∈ S)
    (hiso : ∀ j : n, Function.update z j (!z j) ∉ S) :
    iteratedLiftAndProject (Fintype.card n - 1) (noGoodPolytope S) ≠
      integerHull (noGoodPolytope S) := by
  intro heq
  have hN_pos : 1 ≤ Fintype.card n := Fintype.card_pos
  have hcard : (Finset.univ : Finset n).card = (Fintype.card n - 1) + 1 := by
    rw [Finset.card_univ]; omega
  have hxLP := noGoodWitnessPoint_mem_iteratedLiftAndProject hiso (Fintype.card n - 1)
    Finset.univ hcard
  have hxInt : noGoodWitnessPoint z Finset.univ ∈ integerHull (noGoodPolytope S) := heq ▸ hxLP
  have hge1 := one_le_noGoodSum_of_mem_integerHull hz hxInt
  change 1 ≤ noGoodSum z (noGoodWitnessPoint z Finset.univ) at hge1
  have hpt : noGoodWitnessPoint z Finset.univ =
      fun i ↦ if z i then 1 - 1 / ((Fintype.card n : ℝ) + 1)
        else 1 / ((Fintype.card n : ℝ) + 1) := by
    ext i; simp [noGoodWitnessPoint]
  have hpos : 0 < (Fintype.card n : ℝ) + 1 := by positivity
  rw [hpt, noGoodSum_scaled_point z hpos, le_div_iff₀ hpos] at hge1
  linarith

/-- Equivalence between the `ℓ₁`-sphere isolation condition
`{z' ∈ zeroOnePoints n | ∑ j, |z' j - boolVec z j| = 1} ∩ (boolVec '' S) = ∅` and absence of
Hamming-distance-1 neighbors `Function.update z j (!z j)` in `S`. -/
theorem l1_sphere_inter_noGood_eq_empty_iff {n : Type*} [Fintype n] [DecidableEq n]
    (S : Finset (n → Bool)) (z : n → Bool) :
    {z' ∈ zeroOnePoints n | (∑ j : n, |z' j - boolVec z j|) = 1} ∩
        (boolVec '' (S : Set (n → Bool))) = ∅ ↔
      ∀ j : n, Function.update z j (!z j) ∉ S := by
  have habs_bool (s : n → Bool) (j : n) :
      |boolVec s j - boolVec z j| = if s j ≠ z j then 1 else 0 := by
    cases hsj : s j <;> cases hzj : z j <;> norm_num [boolVec_apply, hsj, hzj]
  rw [Set.eq_empty_iff_forall_notMem]
  refine ⟨fun hempty j hjS ↦ hempty (boolVec (Function.update z j (!z j))) ⟨⟨
      boolVec_mem_zeroOnePoints _, ?_⟩, Function.update z j (!z j), hjS, rfl⟩, ?_⟩
  · simp_rw [habs_bool]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Function.update_of_ne hkj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · rintro hiso _ ⟨⟨_, hsum1⟩, s, hsS, rfl⟩
    simp_rw [habs_bool] at hsum1
    have hcard_cast : (((Finset.univ.filter fun j : n ↦ s j ≠ z j).card : ℝ)) = 1 := by
      rw [← hsum1, Finset.sum_boole]
    have hcard1 : (Finset.univ.filter fun j : n ↦ s j ≠ z j).card = 1 := by
      exact_mod_cast hcard_cast
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard1
    have hs_eq : s = Function.update z j₀ (!z j₀) := funext fun j ↦ by
      by_cases hjj₀ : j = j₀
      · subst hjj₀
        have hmem : j ∈ Finset.univ.filter (fun k ↦ s k ≠ z k) := hj₀ ▸ Finset.mem_singleton_self j
        have hne := (Finset.mem_filter.mp hmem).2
        cases hsj : s j <;> cases hzj : z j <;> simp_all
      · have hnot : j ∉ Finset.univ.filter (fun k ↦ s k ≠ z k) := by
          rw [hj₀, Finset.mem_singleton]; exact hjj₀
        have heq : s j = z j := by
          by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        simp [Function.update_of_ne hjj₀, heq]
    exact hiso j₀ (hs_eq ▸ hsS)

/-- **`ℓ₁`-sphere form of the lift-and-project lower bound on no-good polytopes**: if `z ∈ S` has
empty intersection `{z' ∈ {0, 1}^n | ∑ j, |z' j - boolVec z j| = 1} ∩ (boolVec '' S) = ∅`, then
`iteratedLiftAndProject (Fintype.card n - 1) (noGoodPolytope S) ≠
integerHull (noGoodPolytope S)`. -/
theorem noGood_iteratedLiftAndProject_ne_integerHull_of_l1_isolated {n : Type*} [Fintype n]
    [Nonempty n] {S : Finset (n → Bool)} {z : n → Bool} (hz : z ∈ S)
    (hl1 : {z' ∈ zeroOnePoints n | (∑ j : n, |z' j - boolVec z j|) = 1} ∩
      (boolVec '' (S : Set (n → Bool))) = ∅) :
    iteratedLiftAndProject (Fintype.card n - 1) (noGoodPolytope S) ≠
      integerHull (noGoodPolytope S) := by
  classical
  exact noGood_iteratedLiftAndProject_ne_integerHull_of_isolated hz
    ((l1_sphere_inter_noGood_eq_empty_iff S z).mp hl1)

/-- **Combined statement for no-good polytopes**: for `[Nonempty n]` and nonempty `S : Finset (n →
Bool)`, a branch-and-bound tree of size `≤ 3 * Fintype.card n * S.card` recovers
`integerHull (noGoodPolytope S)`, while `sheraliAdams (Fintype.card n - 1)` fails when `S.card = 1`
and `iteratedLiftAndProject (Fintype.card n - 1)` fails whenever `S` contains an `ℓ₁`-isolated
binary point. -/
theorem noGood_theorem {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {S : Finset (n → Bool)} (hS : S.Nonempty) :
    (∃ T : BBTree n, T.IsSimple ∧ T.size ≤ 3 * Fintype.card n * S.card ∧
      T.hull (noGoodPolytope S) = integerHull (noGoodPolytope S)) ∧
    (S.card = 1 →
      sheraliAdams (Fintype.card n - 1) (noGoodMatrix S) (noGoodRhs S) ≠
        integerHull (noGoodPolytope S)) ∧
    (∀ z ∈ S, {z' ∈ zeroOnePoints n | (∑ j : n, |z' j - boolVec z j|) = 1} ∩
        (boolVec '' (S : Set (n → Bool))) = ∅ →
      iteratedLiftAndProject (Fintype.card n - 1) (noGoodPolytope S) ≠
        integerHull (noGoodPolytope S)) :=
  ⟨exists_noGood_bbTree hS, noGood_sheraliAdams_ne_integerHull_of_card_one,
   fun _ hz hl1 ↦ noGood_iteratedLiftAndProject_ne_integerHull_of_l1_isolated hz hl1⟩

/-- **Zero-dimensionality of `(n - 1)`-variable slices on `noGoodPolytope {0}`**: for any `r : n`,
fixing all coordinates `j ∈ Finset.univ.erase r` to `0` on `noGoodPolytope {fun _ ↦ false}` leaves a
singleton integer hull `{Pi.single r 1}` of affine dimension `0` (rather than `1`). -/
theorem noGoodPolytope_zero_slice_affineDim_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (r : n) :
    Convex.affineDim (integerHull
      (zeroSlice (noGoodPolytope ({fun _ : n ↦ false} : Finset (n → Bool)))
        (Finset.univ.erase r))) = 0 := by
  let P := noGoodPolytope ({fun _ : n ↦ false} : Finset (n → Bool))
  let J := (Finset.univ : Finset n).erase r
  have hsub : integerHull (zeroSlice P J) ⊆ {Pi.single r 1} :=
    convexHull_min (fun z ⟨⟨hzP, hzJ⟩, hzI⟩ ↦ by
      have hz01 : z ∈ zeroOnePoints n :=
        unitCube_inter_intPoints_eq_zeroOnePoints n ▸ ⟨noGoodPolytope_subset_unitCube _ hzP, hzI⟩
      have hne0 := (mem_noGoodPolytope_inter_zeroOnePoints_iff.mp ⟨hzP, hz01⟩).2 _
        (Finset.mem_singleton_self _)
      rcases mem_zeroOnePoints_iff.mp hz01 r with hr0 | hr1
      · refine False.elim (hne0 (funext fun j ↦ ?_))
        by_cases hj : j = r <;> [simp [hj, hr0]; simpa using hzJ j (by simp [J, hj])]
      · exact funext fun j ↦ by
          by_cases hj : j = r <;>
            [simp [hj, hr1]; simpa [Pi.single_eq_of_ne hj] using hzJ j (by simp [J, hj])])
      (convex_singleton _)
  exact Nat.eq_zero_of_le_zero (Convex.affineDim_singleton (Pi.single r 1 : n → ℝ) ▸
    Convex.affineDim_mono hsub)

/-! ### Section 5: Limits of Branch-and-Bound Against Two-Round Lift-and-Project -/

/-- The family $\mathbb{T}^\ell_k = \{T \mid |\mathrm{leaves}(T)| \le k\}$ of branch-and-bound
trees over coordinate type `n` with at most `k` leaves. -/
def boundedLeafTrees (n : Type*) (k : ℕ) : Set (BBTree n) := {T | T.leafCount ≤ k}

/-- Definitional equality for `boundedLeafTrees`. -/
lemma boundedLeafTrees_def (n : Type*) (k : ℕ) :
    boundedLeafTrees n k = {T | T.leafCount ≤ k} := rfl

/-- Membership in `boundedLeafTrees n k` holds iff `T.leafCount ≤ k`. -/
@[simp, grind =] lemma mem_boundedLeafTrees_iff {n : Type*} {k : ℕ} {T : BBTree n} :
    T ∈ boundedLeafTrees n k ↔ T.leafCount ≤ k := Iff.rfl

private lemma exists_nat_six_mul_add_one_of_dvd {n : ℕ} (hn : (6 : ℤ) ∣ ((n : ℤ) - 1)) :
    ∃ r : ℕ, n = 6 * r + 1 := by
  obtain ⟨k, hk⟩ := hn
  have hk_nn : 0 ≤ k := by omega
  refine ⟨k.toNat, ?_⟩
  have hk' : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk_nn
  omega

private lemma exists_polytope_lp_two_base :
    ∃ P : Set (Fin 1 → ℝ), P ⊆ unitCube (Fin 1) ∧ Convex.IsPolytope P ∧
      integerHull P = iteratedLiftAndProject 2 P ∧
      iteratedLiftAndProject 2 P ⊂ ⋂ T ∈ boundedLeafTrees (Fin 1) 1, T.hull P := by
  let A₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
  let b₀ : Fin 1 → ℝ := fun _ ↦ -(1 / 2)
  let P : Set (Fin 1 → ℝ) := cubePolytope A₀ b₀
  have hP_iff (x : Fin 1 → ℝ) : x ∈ P ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 / 2 := by
    simp only [P, mem_cubePolytope_iff, mem_unitCube_iff, Fin.forall_fin_one, Pi.le_def,
      Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      A₀, b₀, Matrix.of_apply]
    constructor
    · rintro ⟨⟨h0, _⟩, h12⟩; exact ⟨h0, by linarith⟩
    · rintro ⟨h0, h12⟩; exact ⟨⟨h0, by linarith⟩, by linarith⟩
  have hP_int : P ∩ zeroOnePoints (Fin 1) = {0} := by
    ext x; simp only [Set.mem_inter_iff, hP_iff, mem_zeroOnePoints_iff, Fin.forall_fin_one,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨_, h12⟩, h0 | h1⟩
      · ext i; rw [Fin.eq_zero i]; exact h0
      · linarith
    · rintro rfl; exact ⟨⟨le_rfl, by norm_num⟩, Or.inl rfl⟩
  have hPI : integerHull P = {0} := by
    rw [integerHull_eq_convexHull_inter_zeroOnePoints (cubePolytope_subset_unitCube A₀ b₀),
      hP_int, convexHull_singleton]
  have hLP1 : liftAndProject P = {0} := by
    refine Set.Subset.antisymm ?_ ?_
    · rw [liftAndProject_def]
      refine (Set.iInter_subset _ (0 : Fin 1)).trans ?_
      have hsub : (P ∩ {x : Fin 1 → ℝ | x 0 = 0}) ∪ (P ∩ {x : Fin 1 → ℝ | x 0 = 1}) ⊆ {0} := by
        rintro x (⟨_, hx0⟩ | ⟨hxP, hx1⟩)
        · rw [Set.mem_singleton_iff]; ext i; rw [Fin.eq_zero i]; exact hx0
        · have h12 := (hP_iff x).mp hxP; rw [Set.mem_ofPred_eq] at hx1; linarith [h12.2]
      exact (convexHull_mono hsub).trans (convexHull_singleton (0 : Fin 1 → ℝ)).subset
    · rw [← hPI]
      exact integerHull_subset_liftAndProject (unitCube_def _ ▸ cubePolytope_subset_unitCube A₀ b₀)
  have hLP2 : iteratedLiftAndProject 2 P = {0} := by
    refine Set.Subset.antisymm ?_
      (hPI ▸ integerHull_subset_iteratedLiftAndProject
        (unitCube_def _ ▸ cubePolytope_subset_unitCube A₀ b₀) (Or.inl (by omega)))
    change liftAndProject (liftAndProject P) ⊆ {0}
    rw [hLP1]; exact liftAndProject_subset_of_convex (convex_singleton 0)
  have hInter : (⋂ T ∈ boundedLeafTrees (Fin 1) 1, T.hull P) = P := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.subset_iInter₂ fun T hT ↦ ?_)
    · have hL := Set.mem_iInter₂.mp hx (BBTree.leaf : BBTree (Fin 1)) (by simp)
      rwa [BBTree.hull_leaf_of_convex (convex_cubePolytope A₀ b₀)] at hL
    · rw [mem_boundedLeafTrees_iff] at hT
      cases T with
      | leaf => rw [BBTree.hull_leaf_of_convex (convex_cubePolytope A₀ b₀)]
      | branch j T₁ T₂ =>
        have h1 := T₁.one_le_leafCount; have h2 := T₂.one_le_leafCount
        simp only [BBTree.leafCount_branch] at hT; omega
  refine ⟨P, cubePolytope_subset_unitCube A₀ b₀, isPolytope_cubePolytope A₀ b₀,
    hPI.trans hLP2.symm, ?_⟩
  rw [hLP2, hInter, Set.ssubset_iff_subset_ne]
  refine ⟨fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx, hP_iff]; norm_num, fun heq ↦ ?_⟩
  have hhalf : (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) ∈ P := by rw [hP_iff]; norm_num
  have hmem0 : (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) ∈ ({0} : Set (Fin 1 → ℝ)) := heq.symm ▸ hhalf
  have h0 := congrFun (Set.mem_singleton_iff.mp hmem0) 0
  norm_num at h0

private def triIdx (r : ℕ) (t : Fin (2 * r)) (c : Fin 3) : Fin (6 * r + 1) :=
  ⟨3 * t.1 + c.1, by omega⟩

private def lastIdx (r : ℕ) : Fin (6 * r + 1) := ⟨6 * r, by omega⟩

private lemma triIdx_inj_iff {r : ℕ} {t₁ t₂ : Fin (2 * r)} {c₁ c₂ : Fin 3} :
    triIdx r t₁ c₁ = triIdx r t₂ c₂ ↔ t₁ = t₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl⟩ ↦ rfl⟩
  have hv := Fin.val_eq_of_eq h; dsimp [triIdx] at hv
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private lemma triIdx_ne_lastIdx {r : ℕ} (t : Fin (2 * r)) (c : Fin 3) :
    triIdx r t c ≠ lastIdx r := by
  intro h; have hv := Fin.val_eq_of_eq h; dsimp [triIdx, lastIdx] at hv; omega

private def triEquiv (r : ℕ) : (Fin (2 * r) × Fin 3) ⊕ Unit ≃ Fin (6 * r + 1) where
  toFun
    | Sum.inl (t, c) => triIdx r t c
    | Sum.inr () => lastIdx r
  invFun j :=
    if hj : j.1 < 6 * r then Sum.inl (⟨j.1 / 3, by omega⟩, ⟨j.1 % 3, by omega⟩)
    else Sum.inr ()
  left_inv
    | Sum.inl (t, c) => by
      have hlt : (triIdx r t c).1 < 6 * r := by dsimp [triIdx]; omega
      simp only [hlt, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq]
      exact ⟨Fin.ext (by dsimp [triIdx]; omega), Fin.ext (by dsimp [triIdx]; omega)⟩
    | Sum.inr () => by simp [lastIdx]
  right_inv j := by
    by_cases hj : j.1 < 6 * r
    · simp only [hj, ↓reduceDIte]; exact Fin.ext (by dsimp [triIdx]; omega)
    · simp only [hj, ↓reduceDIte]; exact Fin.ext (by dsimp [lastIdx]; omega)

private noncomputable def triMatrix (r : ℕ) :
    Matrix ((Fin (2 * r) × Fin 3) ⊕ Unit) (Fin (6 * r + 1)) ℝ :=
  fun row j ↦ match row with
    | Sum.inl (t, e) =>
        (if j = triIdx r t e then -1 else 0) +
          (if j = triIdx r t (e + 1) then -1 else 0) +
          (if j = lastIdx r then -1 else 0)
    | Sum.inr () => if j = lastIdx r then -(2 * (r : ℝ) + 1 / 2) else 1

private def triRhs (r : ℕ) : (Fin (2 * r) × Fin 3) ⊕ Unit → ℝ
  | Sum.inl _ => -2
  | Sum.inr () => 0

private noncomputable def triPolytope (r : ℕ) : Set (Fin (6 * r + 1) → ℝ) :=
  cubePolytope (triMatrix r) (triRhs r)

private lemma mem_triPolytope_iff {r : ℕ} {x : Fin (6 * r + 1) → ℝ} :
    x ∈ triPolytope r ↔
      x ∈ unitCube (Fin (6 * r + 1)) ∧
        (∀ (t : Fin (2 * r)) (e : Fin 3),
          x (triIdx r t e) + x (triIdx r t (e + 1)) + x (lastIdx r) ≤ 2) ∧
        (2 * (r : ℝ) + 1 / 2) * x (lastIdx r) ≤
          ∑ t : Fin (2 * r), ∑ c : Fin 3, x (triIdx r t c) := by
  have hsum_row (z : Fin (6 * r + 1) → ℝ) :
      (triMatrix r *ᵥ z) (Sum.inr ()) =
        (∑ t : Fin (2 * r), ∑ c : Fin 3, z (triIdx r t c)) -
          (2 * (r : ℝ) + 1 / 2) * z (lastIdx r) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← (triEquiv r).sum_comp]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique]
    have hl : ∀ (t : Fin (2 * r)) (c : Fin 3),
        triMatrix r (Sum.inr ()) (triEquiv r (Sum.inl (t, c))) *
          z (triEquiv r (Sum.inl (t, c))) = z (triIdx r t c) := fun t c ↦ by
      simp [triEquiv, triMatrix, triIdx_ne_lastIdx]
    have hr : triMatrix r (Sum.inr ()) (triEquiv r (Sum.inr ())) *
        z (triEquiv r (Sum.inr ())) = -(2 * (r : ℝ) + 1 / 2) * z (lastIdx r) := by
      simp [triEquiv, triMatrix]
    simp_rw [hl, hr]; ring
  have hedge_row (z : Fin (6 * r + 1) → ℝ) (t : Fin (2 * r)) (e : Fin 3) :
      (triMatrix r *ᵥ z) (Sum.inl (t, e)) =
        -(z (triIdx r t e) + z (triIdx r t (e + 1)) + z (lastIdx r)) := by
    simp only [triMatrix, Matrix.mulVec, dotProduct, add_mul, ite_mul, neg_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  rw [triPolytope, mem_cubePolytope_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun t e ↦ ?_, ?_⟩, fun ⟨he, hs⟩ row ↦ ?_⟩
  · have h1 := h (Sum.inl (t, e)); rw [hedge_row] at h1; dsimp [triRhs] at h1; linarith
  · have h2 := h (Sum.inr ()); rw [hsum_row] at h2; dsimp [triRhs] at h2; linarith
  · rcases row with ⟨t, e⟩ | ⟨⟩
    · rw [hedge_row]; dsimp [triRhs]; linarith [he t e]
    · rw [hsum_row]; dsimp [triRhs]; linarith

private lemma triPolytope_inter_last_zero (r : ℕ) :
    triPolytope r ∩ {x | x (lastIdx r) = 0} =
      unitCube (Fin (6 * r + 1)) ∩ {x | x (lastIdx r) = 0} := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_triPolytope_iff]
  refine ⟨fun ⟨⟨hc, _⟩, h0⟩ ↦ ⟨hc, h0⟩, fun ⟨hc, h0⟩ ↦ ⟨⟨hc, fun t e ↦ ?_, ?_⟩, h0⟩⟩
  · have h1 := (mem_unitCube_iff.mp hc (triIdx r t e)).2
    have h2 := (mem_unitCube_iff.mp hc (triIdx r t (e + 1))).2
    linarith
  · rw [h0, mul_zero]
    exact Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun c _ ↦
      (mem_unitCube_iff.mp hc (triIdx r t c)).1

private lemma triPolytope_inter_zeroOnePoints (r : ℕ) :
    triPolytope r ∩ zeroOnePoints (Fin (6 * r + 1)) =
      {z ∈ zeroOnePoints (Fin (6 * r + 1)) | z (lastIdx r) = 0} := by
  ext z; simp only [Set.mem_inter_iff, Set.mem_sep_iff]
  refine ⟨fun ⟨hzP, hz01⟩ ↦ ⟨hz01, ?_⟩, fun ⟨hz01, hz0⟩ ↦ ⟨?_, hz01⟩⟩
  · rcases mem_zeroOnePoints_iff.mp hz01 (lastIdx r) with h0 | h1
    · exact h0
    · obtain ⟨_, he, hsum⟩ := mem_triPolytope_iff.mp hzP
      have htri_le (t : Fin (2 * r)) : ∑ c : Fin 3, z (triIdx r t c) ≤ 1 := by
        have e0 := he t 0; have e1 := he t 1; have e2 := he t 2
        rw [show (0 + 1 : Fin 3) = 1 from rfl] at e0
        rw [show (1 + 1 : Fin 3) = 2 from rfl] at e1
        rw [show (2 + 1 : Fin 3) = 0 from rfl] at e2
        rw [Fin.sum_univ_three]
        rcases mem_zeroOnePoints_iff.mp hz01 (triIdx r t 0) with z0 | z0 <;>
          rcases mem_zeroOnePoints_iff.mp hz01 (triIdx r t 1) with z1 | z1 <;>
          rcases mem_zeroOnePoints_iff.mp hz01 (triIdx r t 2) with z2 | z2 <;>
          linarith
      have htot : ∑ t : Fin (2 * r), ∑ c : Fin 3, z (triIdx r t c) ≤ 2 * (r : ℝ) := by
        have hle := Finset.sum_le_card_nsmul Finset.univ _ (1 : ℝ) fun t _ ↦ htri_le t
        simpa [nsmul_eq_mul] using hle
      rw [h1, mul_one] at hsum; linarith
  · have hsub := triPolytope_inter_last_zero r
    have hmem : z ∈ unitCube (Fin (6 * r + 1)) ∩ {x | x (lastIdx r) = 0} :=
      ⟨zeroOnePoints_subset_unitCube _ hz01, hz0⟩
    exact (hsub.symm ▸ hmem).1

private lemma integerHull_triPolytope (r : ℕ) :
    integerHull (triPolytope r) = unitCube (Fin (6 * r + 1)) ∩ {x | x (lastIdx r) = 0} := by
  have hsub : triPolytope r ⊆ unitCube (Fin (6 * r + 1)) := cubePolytope_subset_unitCube _ _
  rw [integerHull_eq_convexHull_inter_zeroOnePoints hsub, triPolytope_inter_zeroOnePoints]
  have hface := (BBTree.branch (lastIdx r) .leaf .leaf).atom_convexHull_eq
    (zeroOnePoints_subset_unitCube (Fin (6 * r + 1))) [false]
  rw [convexHull_zeroOnePoints] at hface
  simp only [BBTree.atom_branch_false, BBTree.atom_leaf, BBTree.constraintRegion_branch_false,
    BBTree.constraintRegion_leaf, Set.inter_univ] at hface
  exact hface.symm

private lemma liftAndProject_triPolytope_last_one_eq_empty {r : ℕ} (hr : 1 ≤ r) :
    liftAndProject (triPolytope r ∩ {x | x (lastIdx r) = 1}) = ∅ := by
  let Q := triPolytope r ∩ {x | x (lastIdx r) = 1}
  have h1_set : {x : Fin (6 * r + 1) → ℝ | x (lastIdx r) = 1} =
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin (6 * r + 1) ↦ ℝ) (lastIdx r) ⁻¹' {(1 : ℝ)} := rfl
  have hQ_conv : Convex ℝ Q :=
    (convex_cubePolytope _ _).inter (h1_set ▸ (convex_singleton (1 : ℝ)).linear_preimage _)
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hxLP
  have hxQ : x ∈ Q := liftAndProject_subset_of_convex hQ_conv hxLP
  have htri_le (t : Fin (2 * r)) : ∑ c : Fin 3, x (triIdx r t c) ≤ 1 := by
    have hi := mem_liftAndProject_iff.mp hxLP (triIdx r t 0)
    have hH_conv : Convex ℝ {y : Fin (6 * r + 1) → ℝ | ∑ c : Fin 3, y (triIdx r t c) ≤ 1} := by
      let L : (Fin (6 * r + 1) → ℝ) →ₗ[ℝ] ℝ := ∑ c : Fin 3, LinearMap.proj (triIdx r t c)
      have heq : {y : Fin (6 * r + 1) → ℝ | ∑ c : Fin 3, y (triIdx r t c) ≤ 1} =
          L ⁻¹' Set.Iic 1 := by ext y; simp [L]
      exact heq ▸ (convex_Iic (1 : ℝ)).linear_preimage L
    refine convexHull_min ?_ hH_conv hi
    rintro y (⟨⟨hyP, hy_last⟩, hy0⟩ | ⟨⟨hyP, hy_last⟩, hy1⟩)
    · obtain ⟨_, he, _⟩ := mem_triPolytope_iff.mp hyP
      have e1 := he t 1
      rw [show (1 + 1 : Fin 3) = 2 from rfl] at e1
      change ∑ c : Fin 3, y (triIdx r t c) ≤ 1
      rw [Fin.sum_univ_three]
      rw [Set.mem_ofPred_eq] at hy_last hy0; linarith
    · obtain ⟨_, he, _⟩ := mem_triPolytope_iff.mp hyP
      have e0 := he t 0; have e2 := he t 2
      rw [show (0 + 1 : Fin 3) = 1 from rfl] at e0
      rw [show (2 + 1 : Fin 3) = 0 from rfl] at e2
      change ∑ c : Fin 3, y (triIdx r t c) ≤ 1
      rw [Fin.sum_univ_three]
      rw [Set.mem_ofPred_eq] at hy_last hy1; linarith
  have htot : ∑ t : Fin (2 * r), ∑ c : Fin 3, x (triIdx r t c) ≤ 2 * (r : ℝ) := by
    have hle := Finset.sum_le_card_nsmul Finset.univ _ (1 : ℝ) fun t _ ↦ htri_le t
    simpa [nsmul_eq_mul] using hle
  obtain ⟨hxP, hx_last⟩ := hxQ
  have hsum := (mem_triPolytope_iff.mp hxP).2.2
  rw [Set.mem_ofPred_eq] at hx_last
  rw [hx_last, mul_one] at hsum
  have _ := hr
  linarith

private lemma iteratedLiftAndProject_two_triPolytope_eq_integerHull {r : ℕ} (hr : 1 ≤ r) :
    iteratedLiftAndProject 2 (triPolytope r) = integerHull (triPolytope r) := by
  have hsub_box : triPolytope r ⊆ Convex.piBox 0 1 :=
    unitCube_def _ ▸ cubePolytope_subset_unitCube _ _
  refine Set.Subset.antisymm ?_
    (integerHull_subset_iteratedLiftAndProject hsub_box (Or.inl (by omega)))
  rw [iteratedLiftAndProject_succ_eq_iInter hsub_box 1]
  refine (Set.iInter_subset _ (lastIdx r)).trans ?_
  simp only [iteratedLiftAndProject_one]
  rw [liftAndProject_triPolytope_last_one_eq_empty hr, Set.union_empty,
    triPolytope_inter_last_zero, ← integerHull_triPolytope]
  exact convexHull_min (liftAndProject_subset_of_convex (convex_integerHull _))
    (convex_integerHull _)

private def cfgVec (r : ℕ) (cfg : Fin (2 * r) → Fin 3) : Fin (6 * r + 1) → ℝ :=
  fun j ↦ match (triEquiv r).symm j with
    | Sum.inl (t, c) => if c = cfg t then 1 else 0
    | Sum.inr () => 1

private lemma cfgVec_triIdx (r : ℕ) (cfg : Fin (2 * r) → Fin 3) (t : Fin (2 * r)) (c : Fin 3) :
    cfgVec r cfg (triIdx r t c) = if c = cfg t then 1 else 0 := by
  change (match (triEquiv r).symm (triEquiv r (Sum.inl (t, c))) with
    | Sum.inl (t', c') => if c' = cfg t' then (1 : ℝ) else 0
    | Sum.inr () => 1) = _
  simp

private lemma cfgVec_lastIdx (r : ℕ) (cfg : Fin (2 * r) → Fin 3) :
    cfgVec r cfg (lastIdx r) = 1 := by
  change (match (triEquiv r).symm (triEquiv r (Sum.inr ())) with
    | Sum.inl (t', c') => if c' = cfg t' then (1 : ℝ) else 0
    | Sum.inr () => 1) = _
  simp

private lemma cfgVec_mem_zeroOnePoints (r : ℕ) (cfg : Fin (2 * r) → Fin 3) :
    cfgVec r cfg ∈ zeroOnePoints (Fin (6 * r + 1)) := by
  rw [mem_zeroOnePoints_iff]; intro j
  dsimp [cfgVec]
  rcases (triEquiv r).symm j with ⟨t, c⟩ | ⟨⟩
  · dsimp; split_ifs <;> simp
  · exact Or.inr rfl

private lemma exists_triPolytope_leaf_witness {r : ℕ} (hr : 1 ≤ r)
    (T : BBTree (Fin (6 * r + 1))) (hT : T.leafCount ≤ 2 ^ r) :
    ∃ x ∈ T.hull (triPolytope r), x (lastIdx r) = 1 := by
  classical
  have hex_good : ∃ v ∈ T.leaves, ∃ (cfg : Fin (2 * r) → Fin 3),
      cfgVec r cfg ∈ T.constraintRegion v ∧
      ∃ t₀ : Fin (2 * r), ∀ (c : Fin 3) (b : Bool), (triIdx r t₀ c, b) ∉ T.constraints v := by
    by_contra hbad
    push Not at hbad
    let S_leaf (v : List Bool) : Finset (Fin (2 * r) → Fin 3) :=
      Finset.univ.filter fun cfg ↦ cfgVec r cfg ∈ T.constraintRegion v
    have hcover : (Finset.univ : Finset (Fin (2 * r) → Fin 3)) ⊆
        T.leaves.toFinset.biUnion S_leaf := fun cfg _ ↦
      Finset.mem_biUnion.mpr ⟨T.leafOfPoint (cfgVec r cfg),
        List.mem_toFinset.mpr (T.leafOfPoint_mem_leaves _),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          T.mem_constraintRegion_leafOfPoint (cfgVec_mem_zeroOnePoints r cfg)⟩⟩
    have hleaf_bound (v : List Bool) (hv : v ∈ T.leaves.toFinset) :
        (S_leaf v).card ≤ 4 ^ r := by
      by_cases hne : (S_leaf v).Nonempty
      · obtain ⟨cfg₀, hcfg₀⟩ := hne
        have hcfg₀_mem := (Finset.mem_filter.mp hcfg₀).2
        have hall_t := hbad v (List.mem_toFinset.mp hv) cfg₀ hcfg₀_mem
        choose c_fn b_fn hmem_fn using hall_t
        let forbid (t : Fin (2 * r)) : Fin 3 := if b_fn t then c_fn t + 1 else c_fn t
        have hsub_pi : S_leaf v ⊆ Fintype.piFinset fun t ↦ Finset.univ.erase (forbid t) := by
          intro cfg hcfg
          rw [Fintype.mem_piFinset]
          intro t
          have hmem_c := (BBTree.mem_constraintRegion_iff.mp (Finset.mem_filter.mp hcfg).2)
            (triIdx r t (c_fn t), b_fn t) (hmem_fn t)
          rw [cfgVec_triIdx] at hmem_c
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          dsimp [forbid]
          cases hb : b_fn t
          · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hmem_c ⊢
            intro heq; simp [heq.symm] at hmem_c
          · simp only [hb, ↓reduceIte] at hmem_c ⊢
            have hceq : c_fn t = cfg t := by by_contra hne'; simp [hne'] at hmem_c
            rw [← hceq]
            have h3 : ∀ x : Fin 3, x ≠ x + 1 := by decide
            exact h3 (c_fn t)
        have hpi_card : (Fintype.piFinset fun t : Fin (2 * r) ↦
            Finset.univ.erase (forbid t)).card = 4 ^ r := by
          rw [Fintype.card_piFinset]
          have h2 : ∀ t : Fin (2 * r), (Finset.univ.erase (forbid t)).card = 2 := fun t ↦ by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
          simp_rw [h2, Finset.prod_const, Finset.card_fin]
          rw [pow_mul]; norm_num
        exact (Finset.card_le_card hsub_pi).trans_eq hpi_card
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; positivity
    have huniv_card : (Finset.univ : Finset (Fin (2 * r) → Fin 3)).card = 9 ^ r := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]
      norm_num
    have htotal : 9 ^ r ≤ 8 ^ r := calc
      9 ^ r = (Finset.univ : Finset (Fin (2 * r) → Fin 3)).card := huniv_card.symm
      _ ≤ (T.leaves.toFinset.biUnion S_leaf).card := Finset.card_le_card hcover
      _ ≤ ∑ v ∈ T.leaves.toFinset, (S_leaf v).card := Finset.card_biUnion_le
      _ ≤ T.leaves.toFinset.card * 4 ^ r := by
          simpa [smul_eq_mul] using Finset.sum_le_card_nsmul T.leaves.toFinset
            (fun v ↦ (S_leaf v).card) (4 ^ r) hleaf_bound
      _ ≤ T.leafCount * 4 ^ r :=
          Nat.mul_le_mul_right _ (T.leaves.toFinset_card_le.trans_eq T.length_leaves)
      _ ≤ 2 ^ r * 4 ^ r := Nat.mul_le_mul_right _ hT
      _ = 8 ^ r := by rw [← Nat.mul_pow]
    have hlt : 8 ^ r < 9 ^ r := Nat.pow_lt_pow_left (by decide : 8 < 9) (by omega)
    omega
  obtain ⟨v, hv, cfg, hcfgC, t₀, ht₀_free⟩ := hex_good
  let x : Fin (6 * r + 1) → ℝ := fun j ↦
    if ∃ c : Fin 3, j = triIdx r t₀ c then 1 / 2 else cfgVec r cfg j
  have hx_tri_t₀ (c : Fin 3) : x (triIdx r t₀ c) = 1 / 2 := by
    dsimp [x]; split_ifs with hc
    · rfl
    · exact False.elim (hc ⟨c, rfl⟩)
  have hx_tri_ne {t : Fin (2 * r)} (ht : t ≠ t₀) (c : Fin 3) :
      x (triIdx r t c) = if c = cfg t then 1 else 0 := by
    have hnot : ¬ ∃ c' : Fin 3, triIdx r t c = triIdx r t₀ c' := by
      rintro ⟨c', hc'⟩; exact ht (triIdx_inj_iff.mp hc').1
    simp only [x, hnot, ↓reduceIte, cfgVec_triIdx]
  have hx_last : x (lastIdx r) = 1 := by
    have hnot : ¬ ∃ c : Fin 3, lastIdx r = triIdx r t₀ c := by
      rintro ⟨c, hc⟩; exact triIdx_ne_lastIdx t₀ c hc.symm
    simp only [x, hnot, ↓reduceIte, cfgVec_lastIdx]
  have hxC : x ∈ T.constraintRegion v := by
    rw [BBTree.mem_constraintRegion_iff]
    intro ⟨j, b⟩ hjb
    have hnot : ¬ ∃ c : Fin 3, j = triIdx r t₀ c := by
      rintro ⟨c, rfl⟩; exact ht₀_free c b hjb
    simp only [x, hnot, ↓reduceIte]
    exact BBTree.mem_constraintRegion_iff.mp hcfgC ⟨j, b⟩ hjb
  have hxP : x ∈ triPolytope r := by
    rw [mem_triPolytope_iff]
    refine ⟨?_, fun t e ↦ ?_, ?_⟩
    · rw [mem_unitCube_iff]; intro j; dsimp [x]
      split_ifs
      · norm_num
      · exact mem_unitCube_iff.mp (zeroOnePoints_subset_unitCube _
          (cfgVec_mem_zeroOnePoints r cfg)) j
    · by_cases ht : t = t₀
      · subst ht; rw [hx_tri_t₀, hx_tri_t₀, hx_last]; norm_num
      · rw [hx_tri_ne ht, hx_tri_ne ht, hx_last]
        have hne_e : e ≠ e + 1 := by revert e; decide
        by_cases hec : e = cfg t
        · subst hec; simp only [↓reduceIte, hne_e.symm]; norm_num
        · simp only [hec, ↓reduceIte, zero_add]; split_ifs <;> norm_num
    · rw [hx_last, mul_one]
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun t : Fin (2 * r) ↦ ∑ c : Fin 3, x (triIdx r t c)) (Finset.mem_univ t₀)
      have ht₀_sum : ∑ c : Fin 3, x (triIdx r t₀ c) = 3 / 2 := by
        rw [Fin.sum_univ_three, hx_tri_t₀, hx_tri_t₀, hx_tri_t₀]; norm_num
      have hother_sum : ∑ t ∈ Finset.univ.erase t₀, ∑ c : Fin 3, x (triIdx r t c) =
          2 * (r : ℝ) - 1 := by
        have h1 : ∀ t ∈ Finset.univ.erase t₀, ∑ c : Fin 3, x (triIdx r t c) = 1 := fun t ht ↦ by
          have htne : t ≠ t₀ := (Finset.mem_erase.mp ht).1
          simp_rw [hx_tri_ne htne]
          simp
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_erase_of_mem (Finset.mem_univ t₀), Finset.card_fin]
        have h2r_pos : 1 ≤ 2 * r := by omega
        rw [Nat.cast_sub h2r_pos]; push_cast; ring
      linarith
  exact ⟨x, subset_convexHull ℝ _ (Set.mem_iUnion₂.mpr ⟨v, hv, ⟨hxP, hxC⟩⟩), hx_last⟩

/-- **Limits of branch-and-bound against two-round lift-and-project**: for every nonnegative
integer `n` such that `6 ∣ (n - 1)`, there exists a polytope `P ⊆ [0, 1]^n` satisfying
`integerHull P = iteratedLiftAndProject 2 P` and
`iteratedLiftAndProject 2 P ⊂ ⋂ T ∈ boundedLeafTrees (Fin n) (2 ^ ((n - 1) / 6)), T.hull P`. -/
theorem exists_polytope_lp_two_strictSubset_boundedLeafTrees {n : ℕ}
    (hn : (6 : ℤ) ∣ ((n : ℤ) - 1)) :
    ∃ P : Set (Fin n → ℝ), P ⊆ unitCube (Fin n) ∧ Convex.IsPolytope P ∧
      integerHull P = iteratedLiftAndProject 2 P ∧
      iteratedLiftAndProject 2 P ⊂
        ⋂ T ∈ boundedLeafTrees (Fin n) (2 ^ ((n - 1) / 6)), T.hull P := by
  obtain ⟨r, rfl⟩ := exists_nat_six_mul_add_one_of_dvd hn
  have hdiv : (6 * r + 1 - 1) / 6 = r := by omega
  rw [hdiv]
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simpa using exists_polytope_lp_two_base
  · let P := triPolytope r
    have hLP2 := iteratedLiftAndProject_two_triPolytope_eq_integerHull hr_pos
    refine ⟨P, cubePolytope_subset_unitCube _ _, isPolytope_cubePolytope _ _, hLP2.symm, ?_⟩
    rw [hLP2, Set.ssubset_iff_subset_ne]
    refine ⟨Set.subset_iInter₂ fun T _ ↦ T.integerHull_subset_hull
      (cubePolytope_subset_unitCube _ _), fun heq ↦ ?_⟩
    let a : Fin (6 * r + 1) → ℝ := Pi.single (lastIdx r) 1
    have ha_ne : a ≠ 0 := fun h0 ↦ by
      have := congrFun h0 (lastIdx r); simp [a] at this
    have ha_dot (z : Fin (6 * r + 1) → ℝ) : a ⬝ᵥ z = z (lastIdx r) := by
      simp [a, dotProduct, Pi.single_apply]
    let s : Fin (6 * r + 1) → Fin (6 * r + 1) → ℝ :=
      fun j ↦ if j = lastIdx r then 0 else Pi.single j 1
    have hs_mem (j : Fin (6 * r + 1)) : s j ∈ integerHull P := by
      rw [integerHull_triPolytope]
      by_cases hj : j = lastIdx r
      · subst hj; simp [s, zeroOnePoints_subset_unitCube _ (zero_mem_zeroOnePoints _)]
      · refine ⟨?_, by simp [s, hj, Ne.symm hj]⟩
        rw [mem_unitCube_iff]; intro k; simp only [s, hj, ↓reduceIte, Pi.single_apply]
        split_ifs <;> norm_num
    have hs_eq (j : Fin (6 * r + 1)) : a ⬝ᵥ s j = 0 := by
      rw [ha_dot]
      by_cases hj : j = lastIdx r
      · simp [s, hj]
      · simp [s, hj, Ne.symm hj]
    have hs_aff : AffineIndependent ℝ s := by
      rw [affineIndependent_iff_linearIndependent_vsub ℝ s (lastIdx r)]
      refine Fintype.linearIndependent_iff.mpr fun c hc ⟨j, hj⟩ ↦ ?_
      have hj_eval := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj_eval
      rw [Finset.sum_eq_single ⟨j, hj⟩] at hj_eval
      · simpa only [s, hj, ↓reduceIte, vsub_eq_sub, Pi.sub_apply, Pi.zero_apply, sub_zero,
          Pi.single_eq_same, mul_one] using hj_eval
      · rintro ⟨k, hk⟩ _ hkj
        have hne : j ≠ k := fun h ↦ hkj (Subtype.ext h.symm)
        simp [s, hk, hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    let R : Set (Fin (6 * r + 1) → ℝ) :=
      ⋃ T ∈ boundedLeafTrees (Fin (6 * r + 1)) (2 ^ r),
        T.hull P ∩ {x | x (lastIdx r) = 1}
    have hR_sub : R ⊆ unitCube (Fin (6 * r + 1)) :=
      Set.iUnion₂_subset fun T _ ↦ Set.inter_subset_left.trans
        ((T.hull_subset (convex_cubePolytope _ _)).trans (cubePolytope_subset_unitCube _ _))
    have hR_bdd : Bornology.IsBounded R :=
      (isCompact_unitCube (Fin (6 * r + 1))).isBounded.subset hR_sub
    have hleaf_mem : (.leaf : BBTree (Fin (6 * r + 1))) ∈
        boundedLeafTrees (Fin (6 * r + 1)) (2 ^ r) := by
      rw [mem_boundedLeafTrees_iff, BBTree.leafCount_leaf]; exact Nat.one_le_two_pow
    obtain ⟨x₀, hx₀H, hx₀1⟩ := exists_triPolytope_leaf_witness hr_pos .leaf hleaf_mem
    have hR_ne : R.Nonempty := ⟨x₀, Set.mem_iUnion₂.mpr ⟨.leaf, hleaf_mem, ⟨hx₀H, hx₀1⟩⟩⟩
    have hR_ge : ∀ y ∈ R, 1 ≤ a ⬝ᵥ y := by
      rintro y hy; rw [ha_dot]
      obtain ⟨_, _, _, hy1⟩ := Set.mem_iUnion₂.mp hy
      exact (hy1 : y (lastIdx r) = 1).ge
    obtain ⟨xbar, hxbar_mem, hxbar_pos⟩ :=
      height_lemma ha_ne hs_aff hs_eq zero_lt_one hR_bdd hR_ne hR_ge
    have hxbar_inter : xbar ∈ ⋂ T ∈ boundedLeafTrees (Fin (6 * r + 1)) (2 ^ r), T.hull P := by
      refine Set.mem_iInter₂.mpr fun T hT ↦ ?_
      obtain ⟨xT, hxTH, hxT1⟩ := exists_triPolytope_leaf_witness hr_pos T hT
      have hxTR : xT ∈ R := Set.mem_iUnion₂.mpr ⟨T, hT, ⟨hxTH, hxT1⟩⟩
      have hxbar_conv := Set.mem_iInter₂.mp hxbar_mem xT hxTR
      refine convexHull_min (Set.union_subset ?_ (Set.singleton_subset_iff.mpr hxTH))
        (T.convex_hull P) hxbar_conv
      rintro _ ⟨j, rfl⟩
      exact T.integerHull_subset_hull (cubePolytope_subset_unitCube _ _) (hs_mem j)
    have hxbar_PI : xbar ∈ integerHull P := heq ▸ hxbar_inter
    rw [integerHull_triPolytope] at hxbar_PI
    rw [ha_dot] at hxbar_pos
    have hxbar0 : xbar (lastIdx r) = 0 := hxbar_PI.2
    linarith

/-- **Pointwise separation form of the branch-and-bound lower bound**: for every `n : ℕ` with
`6 ∣ (n - 1)`, there exist a polytope `P ⊆ [0, 1]^n` with `iteratedLiftAndProject 2 P =
integerHull P` and a point `x ∈ P \ integerHull P` separated neither by any tree in
`boundedLeafTrees (Fin n) (2 ^ ((n - 1) / 6))` nor by any tree of total size `≤ 2 ^ ((n - 1) / 6)`.
-/
theorem exists_polytope_lp_two_unseparated_by_small_trees {n : ℕ}
    (hn : (6 : ℤ) ∣ ((n : ℤ) - 1)) :
    ∃ P : Set (Fin n → ℝ), P ⊆ unitCube (Fin n) ∧ Convex.IsPolytope P ∧
      iteratedLiftAndProject 2 P = integerHull P ∧
      ∃ x ∈ P \ integerHull P,
        (∀ T ∈ boundedLeafTrees (Fin n) (2 ^ ((n - 1) / 6)), ¬ T.Separates P x) ∧
        (∀ T : BBTree (Fin n), T.size ≤ 2 ^ ((n - 1) / 6) → ¬ T.Separates P x) := by
  obtain ⟨P, hP_cube, hP_poly, hPI_eq, hssub⟩ :=
    exists_polytope_lp_two_strictSubset_boundedLeafTrees hn
  rw [← hPI_eq] at hssub
  obtain ⟨x, hxInter, hxNotPI⟩ := Set.exists_of_ssubset hssub
  have hleaf_mem : (.leaf : BBTree (Fin n)) ∈ boundedLeafTrees (Fin n) (2 ^ ((n - 1) / 6)) := by
    rw [mem_boundedLeafTrees_iff, BBTree.leafCount_leaf]; exact Nat.one_le_two_pow
  have hxP : x ∈ P := by
    have hxL := Set.mem_iInter₂.mp hxInter .leaf hleaf_mem
    rwa [BBTree.hull_leaf_of_convex hP_poly.convex] at hxL
  refine ⟨P, hP_cube, hP_poly, hPI_eq.symm, x, ⟨hxP, hxNotPI⟩,
    fun T hT ↦ ?_, fun T hsize ↦ ?_⟩
  · rw [BBTree.separates_iff, not_not]
    exact Set.mem_iInter₂.mp hxInter T hT
  · rw [BBTree.separates_iff, not_not]
    exact Set.mem_iInter₂.mp hxInter T (T.leafCount_le_size.trans hsize)

end Papers.arxiv_2311_00185
