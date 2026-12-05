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

public import Papers.arxiv_2311_00185.SkewedTrees
public import Papers.arxiv_2311_00185.NoGoodLowerBounds

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Tactic.FinCases

/-!
# Branch-and-Bound Trees with Bounded Height

This module formalizes bounded-height variable-disjunction branch-and-bound operators and their
comparisons with iterated canonical lift-and-project, Balas–Ceria–Cornuéjols sequential
convexification, skewed $k$-trees, and the Sherali–Adams hierarchy from Section 6 of Gérard
Cornuéjols and Yatharth Dubey, *"Branch-and-Bound versus Lift-and-Project Relaxations in
Combinatorial Optimization"* (`arXiv:2311.00185`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_00185.boundedHeightTrees`, `Papers.arxiv_2311_00185.heightOp`:
  bounded-height tree family $\mathbb{T}^h_k = \{\mathcal{T} \mid h(\mathcal{T}) \le k\}$ and
  height-$k$ branch-and-bound operator $T^k(P) = \bigcap_{\mathcal{T} \in \mathbb{T}^h_k}
  \mathcal{T}(P)$, together with convexity, monotonicity, level antitonicity, simple-tree
  characterization `mem_heightOp_iff_forall_isSimple`, and full-height exactness
  `heightOp_card_eq_integerHull`.
- `Papers.arxiv_2311_00185.heightOp_one_eq_liftAndProject`,
  `Papers.arxiv_2311_00185.iteratedLiftAndProject_subset_heightOp`,
  `Papers.arxiv_2311_00185.heightOp_subset_bccOp`,
  `Papers.arxiv_2311_00185.operator_squeeze_chain`,
  `Papers.arxiv_2311_00185.bounded_height_main`:
  base-level identity $T^1(P) = L(P)$, universal squeeze
  $P_I \subseteq L^k(P) \subseteq T^k(P) \subseteq B^k(P) \subseteq P$ for $P \subseteq [0, 1]^n$,
  and the combined main bounded-height theorem.
- `Papers.arxiv_2311_00185.not_iteratedLiftAndProject_one_ssubset_heightOp_one`,
  `Papers.arxiv_2311_00185.not_heightOp_one_ssubset_bccOp_one`,
  `Papers.arxiv_2311_00185.operators_card_eq_integerHull`,
  `Papers.arxiv_2311_00185.operators_unitCube_eq`:
  boundary equalities showing that universal strictness $L^k(P) \subsetneq T^k(P) \subsetneq
  B^k(P)$ fails at $k = 1$, at $k = |n|$, and on $P = [0, 1]^n$.
- `Papers.arxiv_2311_00185.lemma3Polytope`,
  `Papers.arxiv_2311_00185.heightOp_two_lemma3Polytope_ssubset_bccOp`,
  `Papers.arxiv_2311_00185.exists_polytope_heightOp_strictSubset_bccOp`:
  explicit polytope in $[0, 1]^3$ with $T^2(P) = P_I \subsetneq B^2(P)$, generalized to all
  dimensions $n \ge 3$ and all intermediate levels $2 \le k \le n - 1$.
- `Papers.arxiv_2311_00185.remark6Polytope`,
  `Papers.arxiv_2311_00185.exists_polytope_lp_two_strictSubset_heightOp_pred`,
  `Papers.arxiv_2311_00185.exists_polytope_lp_strictSubset_heightOp`,
  `Papers.arxiv_2311_00185.exists_polytope_lp_two_strictSubset_heightOp_div_six`,
  `Papers.arxiv_2311_00185.exists_polytope_lp_two_strictSubset_bccOp_div_six`:
  explicit polytope in $[0, 1]^n$ satisfying $P_I = L^2(P) \subsetneq T^{n-1}(P)$, existential
  strict separation $L^k(P) \subsetneq T^k(P)$ for all $2 \le k \le n - 1$, and linear-height
  separations $P_I = L^2(P) \subsetneq T^{(n-1)/6}(P) \subseteq B^{(n-1)/6}(P)$ when $6 \mid n - 1$.
- `Papers.arxiv_2311_00185.exists_polytope_skewedKTree_strictSubset_heightOp`,
  `Papers.arxiv_2311_00185.exists_polytope_skewedKTree_one_strictSubset_heightOp`,
  `Papers.arxiv_2311_00185.exists_polytope_heightOp_strictSubset_skewedKTree`,
  `Papers.arxiv_2311_00185.remark5_unpermuted_singleton_eq_empty_of_swap`:
  general incomparability between $T^k(P)$ and $\mathcal{T}^{\pi, k}(P)$ in both directions.
- `Papers.arxiv_2311_00185.sheraliAdams_subset_heightOp`,
  `Papers.arxiv_2311_00185.sheraliAdams_subset_hull_of_height_le`,
  `Papers.arxiv_2311_00185.sSup_dotProduct_sheraliAdams_le_hull`,
  `Papers.arxiv_2311_00185.sSup_extendedFormulation_sheraliAdams_le_bb`:
  domination of every height-$k$ branch-and-bound relaxation $\mathcal{T}(P)$ by level-$k$
  Sherali–Adams $SA^k(P)$ both setwise and for linear objective maxima.

## Source correspondence

`main.tex`, Section 6 (, `lines 461–590`):
- Definitions 4 & 5 (`lines 465–472`): `boundedHeightTrees`, `heightOp`, `convex_heightOp`,
  `heightOp_mono`, `heightOp_antitone_level`, `heightOp_zero`, `integerHull_subset_heightOp`,
  `heightOp_subset_of_convex`, `heightOp_card_eq_integerHull`, `mem_heightOp_iff_forall_isSimple`.
- Theorem 8 (, `lines 517–521, 562–564`): `bounded_height_main`,
  `operator_squeeze_chain`.
- Remark 5 (`lines 523–525`): `exists_polytope_skewedKTree_strictSubset_heightOp`,
  `exists_polytope_skewedKTree_one_strictSubset_heightOp`,
  `exists_polytope_heightOp_strictSubset_skewedKTree`,
  `remark5_unpermuted_singleton_eq_empty_of_swap`.
- Lemma 3 (, `lines 529–538`): `heightOp_subset_bccOp`, `lemma3Polytope`,
  `isPolytope_lemma3Polytope`, `lemma3Polytope_subset_unitCube`,
  `heightOp_two_lemma3Polytope_eq_integerHull`, `heightOp_two_lemma3Polytope_ssubset_bccOp`,
  `exists_polytope_heightOp_strictSubset_bccOp`.
- Lemma 4 (, `lines 541–550`): `heightOp_one_eq_liftAndProject`,
  `iteratedLiftAndProject_subset_heightOp`, `iteratedLiftAndProject_subset_heightOp_of_le_card`,
  `exists_polytope_lp_strictSubset_heightOp`.
- Corollary 1 (, `lines 556–558`):
  `boundedHeightTrees_subset_boundedLeafTrees`,
  `exists_polytope_lp_two_strictSubset_heightOp_div_six`.
- Remark 6 (`lines 578–580`): `remark6Polytope`, `isPolytope_remark6Polytope`,
  `remark6Polytope_subset_unitCube`, `iteratedLiftAndProject_two_remark6Polytope`,
  `iteratedLiftAndProject_two_ssubset_heightOp_remark6Polytope`,
  `exists_polytope_lp_two_strictSubset_heightOp_pred`.
- Corollary 2 (`lines 583–585`): `exists_polytope_lp_two_strictSubset_bccOp_div_six`.
- Remark 7 (`lines 587–589`): `sheraliAdams_subset_heightOp`,
  `sheraliAdams_subset_hull_of_height_le`, `sSup_dotProduct_sheraliAdams_le_hull`,
  `sSup_extendedFormulation_sheraliAdams_le_bb`.

## Formalization Notes

- In Section 6 (`lines 518–520, 529–530, 541–542`) of `arXiv:2311.00185`, Theorem 8, Lemma 3,
  and Lemma 4 write strict inclusions $L^k(P) \subsetneq T^k(P) \subsetneq B^k(P)$
  quantified over all polytopes $P \subseteq [0, 1]^n$ and all $k \in [n]$. Universally over $P$
  and $k$, the valid relation is non-strict inclusion $L^k(P) \subseteq T^k(P) \subseteq B^k(P)$:
  at $k = 1$, $L^1(P) = T^1(P) = B^1(P)$ holds for every $P$ (as noted in the proof of Lemma 4 on
  `line 545`); at $k = n$, $L^n(P) = T^n(P) = B^n(P) = P_I$ holds for every $P \subseteq [0, 1]^n$;
  and for $P = [0, 1]^n$, $L^k(P) = T^k(P) = B^k(P) = [0, 1]^n$ holds for all $k \le n$
  (`not_iteratedLiftAndProject_one_ssubset_heightOp_one`, `not_heightOp_one_ssubset_bccOp_one`,
  `operators_card_eq_integerHull`, `operators_unitCube_eq`). As the proof of Lemma 3 (`lines
  535–537`) indicates, strictness holds existentially for $n \ge 3$ and $2 \le k \le n - 1$, proved
  in full generality in `exists_polytope_heightOp_strictSubset_bccOp` and
  `exists_polytope_lp_strictSubset_heightOp`.
- In Section 6 (`line 524`) of `arXiv:2311.00185`, Remark 5 witnesses $T^k(P) \subsetneq
  \mathcal{T}^{\pi, k}(P)$ via the unpermuted singleton
  $P = \{x \mid x_1, \dots, x_k = 1,\; x_{k+1}, \dots, x_n = 1/2\}$. That formula assumes
  $\pi = \mathrm{id}$: for a general variable ordering $\pi$, $\mathcal{T}^{\pi, k}$ branches first
  on $x_{\pi(1)}, \dots, x_{\pi(k)}$, so on $n = 2, k = 1$ with $\pi = (1\ 2)$ the unpermuted
  singleton satisfies $\mathcal{T}^{\pi, 1}(P) = \emptyset = T^1(P)$
  (`remark5_unpermuted_singleton_eq_empty_of_swap`). Setting $x_j = 1$ on the first $k$ variables
  in ordering $\pi$ (and $1/2$ elsewhere) yields $T^k(P) = \emptyset \subsetneq P =
  \mathcal{T}^{\pi, k}(P)$ for every $\pi$ and $1 \le k < n$
  (`exists_polytope_heightOp_strictSubset_skewedKTree`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2311_00185

private lemma convexHull_union_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s t : Set E) : convexHull ℝ (convexHull ℝ s ∪ convexHull ℝ t) = convexHull ℝ (s ∪ t) :=
  Set.Subset.antisymm
    (convexHull_min (Set.union_subset (convexHull_mono Set.subset_union_left)
      (convexHull_mono Set.subset_union_right)) (convex_convexHull ℝ (s ∪ t)))
    (convexHull_mono (Set.union_subset_union (subset_convexHull ℝ s) (subset_convexHull ℝ t)))

private lemma exists_tree_hull_eq_seqConvexHull {n : Type*} (S : Finset n) :
    ∃ T : BBTree n, T.height = S.card ∧ ∀ P : Set (n → ℝ), T.hull P = seqConvexHull P S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨.leaf, by simp, fun P ↦ by simp⟩
  | insert i S hiS ih =>
    obtain ⟨T, hTh, hThull⟩ := ih
    refine ⟨.branch i T T, by simp [Finset.card_insert_of_notMem hiS, hTh]; omega, fun P ↦ ?_⟩
    rw [BBTree.hull_branch, hThull, hThull, ← seqConvexHull_insert]

private lemma finite_zeroOnePoints (n : Type*) [Finite n] : (zeroOnePoints n).Finite := by
  refine (Set.finite_range fun b : n → Bool ↦ fun i ↦ if b i then (1 : ℝ) else 0).subset ?_
  intro z hz
  classical
  refine ⟨fun i ↦ decide (z i = 1), funext fun i ↦ ?_⟩
  rcases hz i with h | h <;> simp [h]

/-! ### Bounded-height tree family $\mathbb{T}^h_k$ and operator $T^k(P)$ -/

/-- The family $\mathbb{T}^h_k = \{\mathcal{T} \mid h(\mathcal{T}) \le k\}$ of branch-and-bound
trees over `n` having height at most `k`. -/
def boundedHeightTrees (n : Type*) (k : ℕ) : Set (BBTree n) := {T | T.height ≤ k}
/-- Definitional equality for `boundedHeightTrees`. -/
lemma boundedHeightTrees_def (n : Type*) (k : ℕ) :
    boundedHeightTrees n k = {T | T.height ≤ k} := rfl
/-- Membership in `boundedHeightTrees n k` means `T.height ≤ k`. -/
@[simp, grind =] lemma mem_boundedHeightTrees_iff {n : Type*} {k : ℕ} {T : BBTree n} :
    T ∈ boundedHeightTrees n k ↔ T.height ≤ k := Iff.rfl
/-- The single-leaf tree belongs to `boundedHeightTrees n k` for every `k`. -/
lemma leaf_mem_boundedHeightTrees (n : Type*) (k : ℕ) :
    (BBTree.leaf : BBTree n) ∈ boundedHeightTrees n k := by simp
/-- `boundedHeightTrees n` is monotone in the height bound `k`. -/
lemma boundedHeightTrees_mono (n : Type*) {k k' : ℕ} (h : k ≤ k') :
    boundedHeightTrees n k ⊆ boundedHeightTrees n k' := fun _ hT ↦ hT.trans h
/-- At height bound `0`, the only tree in `boundedHeightTrees n 0` is `BBTree.leaf`. -/
@[simp] lemma boundedHeightTrees_zero (n : Type*) :
    boundedHeightTrees n 0 = {BBTree.leaf} := by
  ext T; cases T <;> simp

/-- The height-`k` branch-and-bound operator $T^k(P) = \bigcap_{\mathcal{T} \in \mathbb{T}^h_k}
\mathcal{T}(P)$. -/
def heightOp {n : Type*} (k : ℕ) (P : Set (n → ℝ)) : Set (n → ℝ) :=
  ⋂ T ∈ boundedHeightTrees n k, T.hull P
/-- Definitional equality for `heightOp`. -/
lemma heightOp_def {n : Type*} (k : ℕ) (P : Set (n → ℝ)) :
    heightOp k P = ⋂ T ∈ boundedHeightTrees n k, T.hull P := rfl
/-- Membership in `heightOp k P` holds iff `x ∈ T.hull P` for every tree `T` of height at most `k`.
-/
@[simp, grind =] lemma mem_heightOp_iff {n : Type*} {k : ℕ} {P : Set (n → ℝ)} {x : n → ℝ} :
    x ∈ heightOp k P ↔ ∀ T : BBTree n, T.height ≤ k → x ∈ T.hull P := Set.mem_iInter₂
/-- `heightOp k P` is convex for every `k : ℕ` and `P : Set (n → ℝ)`. -/
theorem convex_heightOp {n : Type*} (k : ℕ) (P : Set (n → ℝ)) : Convex ℝ (heightOp k P) :=
  convex_iInter₂ fun T _ ↦ T.convex_hull P
/-- `heightOp k` is monotone with respect to set inclusion. -/
theorem heightOp_mono {n : Type*} (k : ℕ) {P Q : Set (n → ℝ)} (h : P ⊆ Q) :
    heightOp k P ⊆ heightOp k Q := Set.iInter₂_mono fun T _ ↦ T.hull_mono h
/-- `heightOp` is antitone in the height bound `k`: larger height gives a tighter relaxation. -/
theorem heightOp_antitone_level {n : Type*} {k k' : ℕ} (h : k ≤ k') (P : Set (n → ℝ)) :
    heightOp k' P ⊆ heightOp k P :=
  Set.biInter_subset_biInter_left (boundedHeightTrees_mono n h)
/-- At height `0`, `heightOp 0 P = convexHull ℝ P`. -/
@[simp] theorem heightOp_zero {n : Type*} (P : Set (n → ℝ)) :
    heightOp 0 P = convexHull ℝ P := by
  rw [heightOp_def, boundedHeightTrees_zero, Set.biInter_singleton, BBTree.hull_leaf]
/-- On the empty set, `heightOp k ∅ = ∅` for every `k : ℕ`. -/
@[simp] lemma heightOp_empty {n : Type*} (k : ℕ) : heightOp k (∅ : Set (n → ℝ)) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ by
    simpa using mem_heightOp_iff.mp hx BBTree.leaf (Nat.zero_le k)
/-- `heightOp k P` is always contained in `convexHull ℝ P`. -/
theorem heightOp_subset_convexHull {n : Type*} (k : ℕ) (P : Set (n → ℝ)) :
    heightOp k P ⊆ convexHull ℝ P :=
  (heightOp_antitone_level (Nat.zero_le k) P).trans_eq (heightOp_zero P)
/-- Whenever `P` is convex, `heightOp k P ⊆ P`. -/
theorem heightOp_subset_of_convex {n : Type*} (k : ℕ) {P : Set (n → ℝ)} (hP : Convex ℝ P) :
    heightOp k P ⊆ P :=
  (heightOp_subset_convexHull k P).trans hP.convexHull_eq.subset
/-- For any `P ⊆ unitCube n` and `k : ℕ`, `integerHull P ⊆ heightOp k P`. -/
theorem integerHull_subset_heightOp {n : Type*} (k : ℕ) {P : Set (n → ℝ)} (hP : P ⊆ unitCube n) :
    integerHull P ⊆ heightOp k P :=
  Set.subset_iInter₂ fun T _ ↦ T.integerHull_subset_hull hP

/-- Membership in `heightOp k P` is equivalent to membership in `T.hull P` for all simple
(no-repeat) branch-and-bound trees `T` of height at most `k`. -/
theorem mem_heightOp_iff_forall_isSimple {n : Type*} {k : ℕ} {P : Set (n → ℝ)} {x : n → ℝ} :
    x ∈ heightOp k P ↔ ∀ T : BBTree n, T.IsSimple → T.height ≤ k → x ∈ T.hull P := by
  refine ⟨fun hx T _ hTk ↦ mem_heightOp_iff.mp hx T hTk,
    fun h ↦ mem_heightOp_iff.mpr fun T hTk ↦ ?_⟩
  obtain ⟨T', hT's, hT'h, -, hT'hull⟩ := T.exists_isSimple_hull_eq
  rw [← hT'hull P]; exact h T' hT's (hT'h.trans hTk)

/-- At height `Fintype.card n`, `heightOp (Fintype.card n) P` equals `integerHull P` for every
`P ⊆ unitCube n`. -/
theorem heightOp_card_eq_integerHull {n : Type*} [Fintype n] {P : Set (n → ℝ)}
    (hP : P ⊆ unitCube n) : heightOp (Fintype.card n) P = integerHull P := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (integerHull_subset_heightOp _ hP)
  obtain ⟨T, hTh, hThull⟩ := exists_tree_hull_eq_seqConvexHull (Finset.univ : Finset n)
  rw [Finset.card_univ] at hTh
  have hxT := mem_heightOp_iff.mp hx T hTh.le
  rw [hThull P, seqConvexHull_def] at hxT
  rw [integerHull_eq_convexHull_inter_zeroOnePoints hP]
  exact convexHull_mono (s := {x ∈ P | ∀ j ∈ (Finset.univ : Finset n), x j = 0 ∨ x j = 1})
    (t := P ∩ zeroOnePoints n) (fun z hz ↦ ⟨hz.1, fun i ↦ hz.2 i (Finset.mem_univ i)⟩) hxT

/-! ### Universal inclusions between $L^k(P)$, $T^k(P)$, and $B^k(P)$ -/

/-- Unconditional inclusion `heightOp 1 P ⊆ liftAndProject P` at height `1`. -/
theorem heightOp_one_subset_liftAndProject {n : Type*} (P : Set (n → ℝ)) :
    heightOp 1 P ⊆ liftAndProject P := fun x hx ↦ mem_liftAndProject_iff.mpr fun i ↦ by
  simpa [BBTree.hull_branch, convexHull_union_convexHull] using
    mem_heightOp_iff.mp hx (.branch i .leaf .leaf) (by simp)

/-- On any nonempty coordinate type `n`, the height-`1` branch-and-bound operator coincides with
the single-round canonical lift-and-project operator: $T^1(P) = L(P)$. -/
theorem heightOp_one_eq_liftAndProject {n : Type*} [Nonempty n] (P : Set (n → ℝ)) :
    heightOp 1 P = liftAndProject P := by
  refine Set.Subset.antisymm (heightOp_one_subset_liftAndProject P) fun x hx ↦
    mem_heightOp_iff.mpr fun T hT ↦ ?_
  cases T with
  | leaf => rw [BBTree.hull_leaf]; exact liftAndProject_subset_convexHull P hx
  | branch j T₀ T₁ =>
    have h0 : T₀.height = 0 := by simp only [BBTree.height_branch] at hT; omega
    have h1 : T₁.height = 0 := by simp only [BBTree.height_branch] at hT; omega
    obtain rfl : T₀ = .leaf := by simpa using mem_boundedHeightTrees_iff.mpr h0.le
    obtain rfl : T₁ = .leaf := by simpa using mem_boundedHeightTrees_iff.mpr h1.le
    simpa [BBTree.hull_branch, convexHull_union_convexHull] using mem_liftAndProject_iff.mp hx j

/-- **Inclusion of iterated canonical lift-and-project inside the height-`k` operator**: on a
nonempty coordinate set `n`, $L^k(P) \subseteq T^k(P)$ for every `k : ℕ` and `P ⊆ unitCube n`. -/
theorem iteratedLiftAndProject_subset_heightOp {n : Type*} [Nonempty n] (k : ℕ) {P : Set (n → ℝ)}
    (hP : P ⊆ unitCube n) : iteratedLiftAndProject k P ⊆ heightOp k P := by
  induction k generalizing P with
  | zero => rw [iteratedLiftAndProject_zero, heightOp_zero]; exact subset_convexHull ℝ P
  | succ k ih =>
    intro x hx; rw [iteratedLiftAndProject_succ_eq_iInter hP k, Set.mem_iInter] at hx
    rw [mem_heightOp_iff]; intro T hT
    cases T with
    | leaf =>
      rw [BBTree.hull_leaf]; let i₀ : n := ‹Nonempty n›.some
      have hsub (a : ℝ) : iteratedLiftAndProject k (P ∩ {x | x i₀ = a}) ⊆ convexHull ℝ P :=
        (iteratedLiftAndProject_mono k (Set.inter_subset_left.trans (subset_convexHull ℝ P))).trans
          (iteratedLiftAndProject_subset_of_convex k (convex_convexHull ℝ P))
      exact convexHull_min (Set.union_subset (hsub 0) (hsub 1)) (convex_convexHull ℝ P) (hx i₀)
    | branch j T₀ T₁ =>
      have hT₀ : T₀.height ≤ k := by simp only [BBTree.height_branch] at hT; omega
      have hT₁ : T₁.height ≤ k := by simp only [BBTree.height_branch] at hT; omega
      rw [BBTree.hull_branch]; refine convexHull_mono (Set.union_subset_union ?_ ?_) (hx j)
      · exact fun _ hz ↦ mem_heightOp_iff.mp (ih (Set.inter_subset_left.trans hP) hz) T₀ hT₀
      · exact fun _ hz ↦ mem_heightOp_iff.mp (ih (Set.inter_subset_left.trans hP) hz) T₁ hT₁

/-- For a finite variable set `n`, `iteratedLiftAndProject k P ⊆ heightOp k P` holds for all
`k ≤ Fintype.card n` and `P ⊆ unitCube n` without assuming `Nonempty n`. -/
theorem iteratedLiftAndProject_subset_heightOp_of_le_card {n : Type*} [Fintype n] {k : ℕ}
    (hk : k ≤ Fintype.card n) {P : Set (n → ℝ)} (hP : P ⊆ unitCube n) :
    iteratedLiftAndProject k P ⊆ heightOp k P := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [iteratedLiftAndProject_zero, heightOp_zero]; exact subset_convexHull ℝ P
  · have : Nonempty n := Fintype.card_pos_iff.mp (hk_pos.trans_le hk)
    exact iteratedLiftAndProject_subset_heightOp k hP

/-- **Inclusion of the height-`k` branch-and-bound operator inside Balas–Ceria–Cornuéjols
sequential convexification**: $T^k(P) \subseteq B^k(P)$ for every `k : ℕ` and `P : Set (n → ℝ)`. -/
theorem heightOp_subset_bccOp {n : Type*} (k : ℕ) (P : Set (n → ℝ)) :
    heightOp k P ⊆ bccOp k P := fun x hx ↦ mem_bccOp_iff.mpr fun S hS ↦ by
  obtain ⟨T, hTh, hThull⟩ := exists_tree_hull_eq_seqConvexHull S
  rw [← hThull P]; exact mem_heightOp_iff.mp hx T (hTh.trans_le hS.le)

/-- **Universal operator squeeze chain**: for any convex `P ⊆ unitCube n` and `k ≤ Fintype.card n`,
$P_I \subseteq L^k(P) \subseteq T^k(P) \subseteq B^k(P) \subseteq P$. -/
theorem operator_squeeze_chain {n : Type*} [Fintype n] {k : ℕ} (hk : k ≤ Fintype.card n)
    {P : Set (n → ℝ)} (hP_conv : Convex ℝ P) (hP_cube : P ⊆ unitCube n) :
    integerHull P ⊆ iteratedLiftAndProject k P ∧ iteratedLiftAndProject k P ⊆ heightOp k P ∧
      heightOp k P ⊆ bccOp k P ∧ bccOp k P ⊆ P :=
  ⟨integerHull_subset_iteratedLiftAndProject hP_cube (Or.inr hP_conv),
    iteratedLiftAndProject_subset_heightOp_of_le_card hk hP_cube,
    heightOp_subset_bccOp k P, bccOp_subset_of_convex hk hP_conv⟩

/-! ### Boundary equalities refuting universal strictness -/

/-- At `k = 1`, strict inclusion `iteratedLiftAndProject 1 P ⊂ heightOp 1 P` never holds. -/
theorem not_iteratedLiftAndProject_one_ssubset_heightOp_one {n : Type*} (P : Set (n → ℝ)) :
    ¬ (iteratedLiftAndProject 1 P ⊂ heightOp 1 P) :=
  fun h ↦ h.2 (heightOp_one_subset_liftAndProject P)
/-- On any nonempty coordinate type `n`, `heightOp 1 P = bccOp 1 P` for all `P`. -/
theorem heightOp_one_eq_bccOp_one {n : Type*} [Nonempty n] (P : Set (n → ℝ)) :
    heightOp 1 P = bccOp 1 P :=
  (heightOp_one_eq_liftAndProject P).trans (bccOp_one_eq_liftAndProject P).symm
/-- On any nonempty coordinate type `n`, strict inclusion `heightOp 1 P ⊂ bccOp 1 P` never holds.
-/
theorem not_heightOp_one_ssubset_bccOp_one {n : Type*} [Nonempty n] (P : Set (n → ℝ)) :
    ¬ (heightOp 1 P ⊂ bccOp 1 P) := fun h ↦ h.ne (heightOp_one_eq_bccOp_one P)
/-- At `k = Fintype.card n`, all three operators collapse to `integerHull P` on `P ⊆ unitCube n`. -/
theorem operators_card_eq_integerHull {n : Type*} [Fintype n] {P : Set (n → ℝ)}
    (hP : P ⊆ unitCube n) :
    iteratedLiftAndProject (Fintype.card n) P = heightOp (Fintype.card n) P ∧
      heightOp (Fintype.card n) P = bccOp (Fintype.card n) P := by
  rw [iteratedLiftAndProject_card_eq_integerHull hP, heightOp_card_eq_integerHull hP,
    bccOp_card_eq_integerHull hP]
  exact ⟨rfl, rfl⟩
/-- On the full hypercube `unitCube n`, all three operators equal `unitCube n` at every level
`k ≤ Fintype.card n`. -/
theorem operators_unitCube_eq {n : Type*} [Fintype n] {k : ℕ} (hk : k ≤ Fintype.card n) :
    iteratedLiftAndProject k (unitCube n) = unitCube n ∧
      heightOp k (unitCube n) = unitCube n ∧ bccOp k (unitCube n) = unitCube n := by
  obtain ⟨h1, h2, h3, h4⟩ := operator_squeeze_chain hk (convex_unitCube n) Set.Subset.rfl
  rw [integerHull_unitCube] at h1
  exact ⟨Set.Subset.antisymm (h2.trans (h3.trans h4)) h1,
    Set.Subset.antisymm (h3.trans h4) (h1.trans h2),
    Set.Subset.antisymm h4 (h1.trans (h2.trans h3))⟩

/-! ### Explicit $\mathbb{R}^3$ separation and general separation $T^k(P) \subsetneq B^k(P)$ -/

private def bccSepBinaryGens (n k : ℕ) (hk : k < n) : Set (Fin n → ℝ) :=
  {z ∈ zeroOnePoints (Fin n) | z ⟨k - 1, by omega⟩ = z ⟨k, hk⟩}

private noncomputable def bccSepFracPoint {n k : ℕ} (j : Fin (k + 1)) : Fin n → ℝ := fun r ↦
  if j.1 = k then
    if r.1 = k then 1 / 2 else 0
  else if j.1 = k - 1 then
    if r.1 < k - 1 then 1 else if r.1 = k - 1 then 1 / 2 else if r.1 = k then 1 else 0
  else
    if r.1 = j.1 then 1 / 2 else if r.1 = k then 1 else 0

private noncomputable def bccSepPolytope (n k : ℕ) (hk : k < n) : Set (Fin n → ℝ) :=
  convexHull ℝ (bccSepBinaryGens n k hk ∪ Set.range (bccSepFracPoint (n := n) (k := k)))

private lemma bccSepFracPoint_mem_unitCube {n k : ℕ} (j : Fin (k + 1)) :
    bccSepFracPoint (n := n) j ∈ unitCube (Fin n) := by
  rw [mem_unitCube_iff]
  intro r
  simp only [bccSepFracPoint]
  split_ifs <;> norm_num

private lemma bccSepFracPoint_zero_or_one_of_ne {n k : ℕ} (j : Fin (k + 1)) {r : Fin n}
    (hr : r.1 ≠ j.1) :
    bccSepFracPoint (n := n) j r = 0 ∨ bccSepFracPoint (n := n) j r = 1 := by
  simp only [bccSepFracPoint]
  by_cases hjk : j.1 = k
  · have hrk : r.1 ≠ k := hjk ▸ hr; simp [hjk, hrk]
  · simp only [hjk, ↓reduceIte]; by_cases hjk1 : j.1 = k - 1
    · have hrk1 : r.1 ≠ k - 1 := hjk1 ▸ hr
      simp only [hjk1, ↓reduceIte, hrk1]; rcases lt_or_ge r.1 (k - 1) with hlt | hge
      · exact Or.inr (by simp [hlt])
      · by_cases hrk : r.1 = k <;> simp [not_lt.mpr hge, hrk]
    · simp only [hjk1, hr, ↓reduceIte]; by_cases hrk : r.1 = k <;> simp [hrk]

private lemma bccSepGens_subset_unitCube {n k : ℕ} (hk : k < n) :
    bccSepBinaryGens n k hk ∪ Set.range (bccSepFracPoint (n := n) (k := k)) ⊆ unitCube (Fin n) := by
  rintro x (hx | ⟨j, rfl⟩)
  · exact zeroOnePoints_subset_unitCube (Fin n) hx.1
  · exact bccSepFracPoint_mem_unitCube j

private lemma isPolytope_bccSepPolytope {n k : ℕ} (hk : k < n) :
    Convex.IsPolytope (bccSepPolytope n k hk) := by
  have hB_fin : (bccSepBinaryGens n k hk).Finite :=
    (finite_zeroOnePoints (Fin n)).subset fun _ hx ↦ hx.1
  have hfin : (bccSepBinaryGens n k hk ∪ Set.range (bccSepFracPoint (n := n) (k := k))).Finite :=
    hB_fin.union (Set.finite_range _)
  exact Convex.isPolytope_iff.mpr ⟨hfin.toFinset, by simp [bccSepPolytope]⟩

private lemma bccSepPolytope_subset_unitCube {n k : ℕ} (hk : k < n) :
    bccSepPolytope n k hk ⊆ unitCube (Fin n) :=
  convexHull_min (bccSepGens_subset_unitCube hk) (convex_unitCube (Fin n))

private def adaptiveSepTree {n : ℕ} (k : ℕ) (hk : k < n) : ℕ → Bool → BBTree (Fin n)
  | 0, true => .branch ⟨k, hk⟩ .leaf .leaf
  | 0, false => .branch ⟨k - 1, by omega⟩ .leaf .leaf
  | m + 1, allZero =>
      if hm : m < n then
        .branch ⟨m, hm⟩ (adaptiveSepTree k hk m allZero) (adaptiveSepTree k hk m false)
      else .leaf

private lemma adaptiveSepTree_height {n k : ℕ} (hk : k < n) :
    ∀ (m : ℕ), m ≤ k - 1 → ∀ allZero : Bool, (adaptiveSepTree k hk m allZero).height = m + 1
  | 0, _, true => by simp [adaptiveSepTree]
  | 0, _, false => by simp [adaptiveSepTree]
  | m + 1, hm_le, allZero => by
    have hm : m < n := by omega
    simp [adaptiveSepTree, hm, adaptiveSepTree_height hk m (by omega)]; omega

private lemma adaptiveSepTree_leaf_dichotomy {n k : ℕ} (hk : k < n) :
    ∀ {m : ℕ} (_ : m ≤ k - 1) (allZero : Bool) {v : List Bool}
      (_ : v ∈ (adaptiveSepTree k hk m allZero).leaves) {x : Fin n → ℝ}
      (_ : x ∈ (adaptiveSepTree k hk m allZero).constraintRegion v)
      (_ : if allZero then ∀ r : Fin n, m ≤ r.1 → r.1 < k - 1 → x r = 0
           else ∃ r : Fin n, m ≤ r.1 ∧ r.1 < k - 1 ∧ x r = 1),
      ((∀ r : Fin n, r.1 < k - 1 → x r = 0) ∧ (x ⟨k, hk⟩ = 0 ∨ x ⟨k, hk⟩ = 1)) ∨
        ((∃ r : Fin n, r.1 < k - 1 ∧ x r = 1) ∧
          (x ⟨k - 1, by omega⟩ = 0 ∨ x ⟨k - 1, by omega⟩ = 1))
  | 0, _, true, v, hv, x, hx, hinv => by
    have hv' : v = [false] ∨ v = [true] := by simpa [adaptiveSepTree] using hv
    rcases hv' with rfl | rfl
    · exact Or.inl ⟨fun r hr ↦ hinv r (Nat.zero_le _) hr,
        Or.inl (by simpa [adaptiveSepTree] using hx)⟩
    · exact Or.inl ⟨fun r hr ↦ hinv r (Nat.zero_le _) hr,
        Or.inr (by simpa [adaptiveSepTree] using hx)⟩
  | 0, _, false, v, hv, x, hx, hinv => by
    have hv' : v = [false] ∨ v = [true] := by simpa [adaptiveSepTree] using hv
    obtain ⟨r, -, hr_lt, hxr⟩ := hinv
    rcases hv' with rfl | rfl
    · exact Or.inr ⟨⟨r, hr_lt, hxr⟩, Or.inl (by simpa [adaptiveSepTree] using hx)⟩
    · exact Or.inr ⟨⟨r, hr_lt, hxr⟩, Or.inr (by simpa [adaptiveSepTree] using hx)⟩
  | m + 1, hm_le, allZero, v, hv, x, hx, hinv => by
    have hm : m < n := by omega
    simp only [adaptiveSepTree, hm, ↓reduceDIte, BBTree.leaves_branch, List.mem_append,
      List.mem_map] at hv
    rcases hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · simp only [adaptiveSepTree, hm, ↓reduceDIte, BBTree.constraintRegion_branch_false,
        Set.mem_inter_iff, Set.mem_ofPred_eq] at hx
      refine adaptiveSepTree_leaf_dichotomy hk (by omega) allZero hw hx.2 ?_
      cases allZero
      · obtain ⟨r, hrm, hr_lt, hxr⟩ := hinv; exact ⟨r, by omega, hr_lt, hxr⟩
      · intro r hrm hr_lt; rcases eq_or_lt_of_le hrm with heq | hlt
        · have hrm_eq : r = ⟨m, hm⟩ := Fin.ext heq.symm; exact hrm_eq ▸ hx.1
        · exact hinv r hlt hr_lt
    · simp only [adaptiveSepTree, hm, ↓reduceDIte, BBTree.constraintRegion_branch_true,
        Set.mem_inter_iff, Set.mem_ofPred_eq] at hx
      exact adaptiveSepTree_leaf_dichotomy hk (by omega) false hw hx.2
        ⟨⟨m, hm⟩, le_rfl, show m < k - 1 by omega, hx.1⟩

private lemma bccSepFracPoint_not_dichotomy {n k : ℕ} (hk₂ : 2 ≤ k) (hk : k < n)
    (j : Fin (k + 1)) :
    ¬ (((∀ r : Fin n, r.1 < k - 1 → bccSepFracPoint (n := n) j r = 0) ∧
          (bccSepFracPoint (n := n) j ⟨k, hk⟩ = 0 ∨ bccSepFracPoint (n := n) j ⟨k, hk⟩ = 1)) ∨
        ((∃ r : Fin n, r.1 < k - 1 ∧ bccSepFracPoint (n := n) j r = 1) ∧
          (bccSepFracPoint (n := n) j ⟨k - 1, by omega⟩ = 0 ∨
            bccSepFracPoint (n := n) j ⟨k - 1, by omega⟩ = 1))) := by
  rintro (⟨hall0, hk01⟩ | ⟨⟨r, hr_lt, hxr1⟩, hk1_01⟩)
  · by_cases hjk : j.1 = k
    · simp [bccSepFracPoint, hjk] at hk01
    · by_cases hjk1 : j.1 = k - 1
      · have h0_lt : (0 : ℕ) < k - 1 := by omega
        have h0 := hall0 ⟨0, by omega⟩ h0_lt
        simp only [bccSepFracPoint, hjk, ↓reduceIte] at h0; simp [hjk1, h0_lt] at h0
      · have hj_lt : j.1 < k - 1 := by omega
        have hj := hall0 ⟨j.1, by omega⟩ hj_lt; simp [bccSepFracPoint, hjk, hjk1] at hj
  · by_cases hjk : j.1 = k
    · have hrk : r.1 ≠ k := by omega
      simp [bccSepFracPoint, hjk, hrk] at hxr1
    · by_cases hjk1 : j.1 = k - 1
      · simp only [bccSepFracPoint, hjk, ↓reduceIte] at hk1_01; simp [hjk1] at hk1_01
      · have hrk : r.1 ≠ k := by omega
        by_cases hrj : r.1 = j.1
        · simp [bccSepFracPoint, hjk, hjk1, hrj] at hxr1
        · simp [bccSepFracPoint, hjk, hjk1, hrj, hrk] at hxr1

private lemma heightOp_bccSepPolytope_eq_integerHull {n k : ℕ} (hk₂ : 2 ≤ k) (hk : k < n) :
    heightOp k (bccSepPolytope n k hk) = integerHull (bccSepPolytope n k hk) ∧
      integerHull (bccSepPolytope n k hk) = convexHull ℝ (bccSepBinaryGens n k hk) := by
  let T := adaptiveSepTree k hk (k - 1) true
  have hTh : T.height = k := by
    change (adaptiveSepTree k hk (k - 1) true).height = k
    rw [adaptiveSepTree_height hk (k - 1) le_rfl true]; omega
  have hB_sub_int :
      convexHull ℝ (bccSepBinaryGens n k hk) ⊆ integerHull (bccSepPolytope n k hk) := by
    rw [integerHull_eq_convexHull_inter_zeroOnePoints (bccSepPolytope_subset_unitCube hk)]
    exact convexHull_mono fun z hz ↦ ⟨subset_convexHull ℝ _ (Or.inl hz), hz.1⟩
  have hT_sub_B : T.hull (bccSepPolytope n k hk) ⊆ convexHull ℝ (bccSepBinaryGens n k hk) := by
    refine convexHull_min (Set.iUnion₂_subset fun v hv ↦ ?_) (convex_convexHull ℝ _)
    rw [bccSepPolytope, T.atom_convexHull_eq (bccSepGens_subset_unitCube hk) v]
    refine convexHull_mono fun g ⟨hgG, hgv⟩ ↦ ?_
    rcases hgG with hgB | ⟨j, rfl⟩
    · exact hgB
    · exact False.elim (bccSepFracPoint_not_dichotomy hk₂ hk j
        (adaptiveSepTree_leaf_dichotomy hk le_rfl true hv hgv fun r hge hlt ↦ by omega))
  have hheight_sub_T : heightOp k (bccSepPolytope n k hk) ⊆ T.hull (bccSepPolytope n k hk) :=
    fun _ hx ↦ mem_heightOp_iff.mp hx T hTh.le
  exact ⟨Set.Subset.antisymm (hheight_sub_T.trans (hT_sub_B.trans hB_sub_int))
      (integerHull_subset_heightOp k (bccSepPolytope_subset_unitCube hk)),
    Set.Subset.antisymm
      ((T.integerHull_subset_hull (bccSepPolytope_subset_unitCube hk)).trans hT_sub_B) hB_sub_int⟩

private lemma heightOp_bccSepPolytope_ssubset_bccOp {n k : ℕ} (hk₂ : 2 ≤ k) (hk : k < n) :
    heightOp k (bccSepPolytope n k hk) ⊂ bccOp k (bccSepPolytope n k hk) := by
  let P := bccSepPolytope n k hk
  obtain ⟨hT_eq, hint_eq⟩ := heightOp_bccSepPolytope_eq_integerHull hk₂ hk
  let iprev : Fin n := ⟨k - 1, by omega⟩; let ilast : Fin n := ⟨k, hk⟩
  have hiprev_ne : iprev ≠ ilast := fun h ↦ by have := Fin.mk.inj h; omega
  let a : Fin n → ℝ := -Pi.single iprev 1 + Pi.single ilast 1
  have ha_ne : a ≠ 0 := fun h0 ↦ by
    have := congrFun h0 ilast; simp [a, Pi.single_eq_of_ne hiprev_ne.symm] at this
  let s : Fin n → (Fin n → ℝ) := fun i ↦
    if i = ilast then 0
    else if i = iprev then Pi.single iprev 1 + Pi.single ilast 1 else Pi.single i 1
  have hs_mem (i : Fin n) : s i ∈ bccSepBinaryGens n k hk := by
    dsimp only [s, bccSepBinaryGens]; by_cases hil : i = ilast
    · simp [hil]
    · simp only [hil, ↓reduceIte]; by_cases hip : i = iprev
      · simp only [hip, ↓reduceIte]; refine ⟨fun r ↦ ?_, ?_⟩
        · by_cases hrp : r = iprev
          · subst hrp; right; simp [Pi.single_eq_of_ne hiprev_ne]
          · by_cases hrl : r = ilast
            · subst hrl; right; simp [Pi.single_eq_of_ne hiprev_ne.symm]
            · left; simp [Pi.single_eq_of_ne hrp, Pi.single_eq_of_ne hrl]
        · change (Pi.single iprev (1 : ℝ) + Pi.single ilast (1 : ℝ) : Fin n → ℝ) iprev =
            (Pi.single iprev (1 : ℝ) + Pi.single ilast (1 : ℝ) : Fin n → ℝ) ilast
          simp [Pi.single_eq_of_ne hiprev_ne, Pi.single_eq_of_ne hiprev_ne.symm]
      · simp only [hip, ↓reduceIte]; refine ⟨fun r ↦ ?_, ?_⟩
        · by_cases hri : r = i <;> [right; left] <;> simp [hri]
        · change (Pi.single i (1 : ℝ) : Fin n → ℝ) iprev =
            (Pi.single i (1 : ℝ) : Fin n → ℝ) ilast
          rw [Pi.single_eq_of_ne (Ne.symm hip), Pi.single_eq_of_ne (Ne.symm hil)]
  have hs_aff : AffineIndependent ℝ s := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ s ilast]
    refine Fintype.linearIndependent_iff.mpr fun c hc u ↦ ?_
    have hval := congrFun hc u.1; have hs_ilast : s ilast = 0 := by simp [s]
    simp only [vsub_eq_sub, hs_ilast, sub_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hval
    rw [Finset.sum_eq_single u] at hval
    · have hu_diag : s u.1 u.1 = 1 := by
        dsimp only [s]; rw [ite_eq_right_iff.mpr fun h ↦ (u.2 h).elim]
        by_cases hup : u.1 = iprev
        · rw [hup]; simp [Pi.single_eq_of_ne hiprev_ne]
        · simp [hup]
      simpa [hu_diag] using hval
    · intro w _ hwu; have hwu_val : w.1 ≠ u.1 := fun h ↦ hwu (Subtype.ext h)
      have hw_off : s w.1 u.1 = 0 := by
        dsimp only [s]; rw [ite_eq_right_iff.mpr fun h ↦ (w.2 h).elim]
        by_cases hwp : w.1 = iprev
        · rw [hwp]; have hu_ne_iprev : u.1 ≠ iprev := hwp ▸ hwu_val.symm
          simp [Pi.single_eq_of_ne hu_ne_iprev, Pi.single_eq_of_ne u.2]
        · simp [hwp, Pi.single_eq_of_ne hwu_val.symm]
      simp [hw_off]
    · intro hu; exact False.elim (hu (Finset.mem_univ u))
  have ha_dot (x : Fin n → ℝ) : a ⬝ᵥ x = -x iprev + x ilast := by
    simp [a, add_dotProduct, neg_dotProduct]
  have hs_eq (i : Fin n) : a ⬝ᵥ s i = 0 := by rw [ha_dot, (hs_mem i).2]; ring
  let R : Set (Fin n → ℝ) := Set.range (bccSepFracPoint (n := n) (k := k))
  have hR_ge : ∀ r ∈ R, (1 / 2 : ℝ) ≤ a ⬝ᵥ r := by
    rintro _ ⟨j, rfl⟩; rw [ha_dot]; dsimp only [bccSepFracPoint, iprev, ilast]
    by_cases hjk : j.1 = k
    · have hk1_ne : k - 1 ≠ k := by omega
      simp [hjk, hk1_ne]
    · simp only [hjk, ↓reduceIte]; by_cases hjk1 : j.1 = k - 1
      · have hk1_not_lt : ¬ k - 1 < k - 1 := lt_irrefl _
        have hk_not_lt : ¬ k < k - 1 := by omega
        have hk_ne_k1 : k ≠ k - 1 := by omega
        simp only [hjk1, ↓reduceIte, hk1_not_lt, hk_not_lt, hk_ne_k1]; norm_num
      · have hk1_ne_j : k - 1 ≠ j.1 := by omega
        have hk1_ne_k : k - 1 ≠ k := by omega
        have hk_ne_j : k ≠ j.1 := by omega
        simp only [hjk1, ↓reduceIte, hk1_ne_j, hk1_ne_k, hk_ne_j]; norm_num
  obtain ⟨xbar, hxbar_mem, hxbar_pos⟩ :=
    height_lemma ha_ne hs_aff hs_eq (by norm_num : (0 : ℝ) < 1 / 2)
      (Set.finite_range _).isBounded (Set.range_nonempty _) hR_ge
  have hxbar_bcc : xbar ∈ bccOp k P := mem_bccOp_iff.mpr fun S hS ↦ by
    let emb : Fin (k + 1) ↪ Fin n := ⟨fun j ↦ ⟨j.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
    let F : Finset (Fin n) := Finset.univ.map emb
    have hF_card : F.card = k + 1 := by simp [F]
    have hsdiff_pos : 0 < (F \ S).card := by
      have hle := Finset.card_sdiff_add_card_inter F S
      have hinter : (F ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hsdiff_pos
    obtain ⟨huF, huS⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp huF
    refine convexHull_min ?_ (convex_seqConvexHull P S)
      (Set.mem_iInter₂.mp hxbar_mem (bccSepFracPoint j) ⟨j, rfl⟩)
    rintro y (⟨i, rfl⟩ | hy_eq)
    · exact integerHull_subset_seqConvexHull (bccSepPolytope_subset_unitCube hk) S
        (hint_eq.symm ▸ subset_convexHull ℝ _ (hs_mem i))
    · rw [Set.mem_singleton_iff.mp hy_eq]
      refine subset_convexHull ℝ _ ⟨subset_convexHull ℝ _ (Or.inr ⟨j, rfl⟩), fun r hrS ↦ ?_⟩
      exact bccSepFracPoint_zero_or_one_of_ne j fun hrj ↦ huS ((Fin.ext hrj : r = emb j) ▸ hrS)
  have hxbar_not_int : xbar ∉ heightOp k P := by
    rw [hT_eq, hint_eq]; intro hx_conv
    have hzero : xbar ∈ {x : Fin n → ℝ | a ⬝ᵥ x = 0} :=
      convexHull_min (fun z hz ↦ by change a ⬝ᵥ z = 0; rw [ha_dot, hz.2]; ring)
        (fun x hx y hy u v _ _ _ ↦ by
          simp only [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at hx hy ⊢
          rw [hx, hy]; ring) hx_conv
    change a ⬝ᵥ xbar = 0 at hzero; linarith
  exact lt_iff_le_not_ge.mpr ⟨heightOp_subset_bccOp k P, fun hsub ↦ hxbar_not_int (hsub hxbar_bcc)⟩

/-- Explicit polytope in `[0, 1]^3` separating the height-`2` branch-and-bound operator $T^2(P)$
from Balas–Ceria–Cornuéjols sequential convexification $B^2(P)$:
`conv {![0,0,0], ![1,0,0], ![0,1,1], ![1,1,1], ![0,0,1/2], ![1/2,0,1], ![1,1/2,1]}`. -/
noncomputable def lemma3Polytope : Set (Fin 3 → ℝ) :=
  convexHull ℝ {![0, 0, 0], ![1, 0, 0], ![0, 1, 1], ![1, 1, 1],
    ![0, 0, 1 / 2], ![1 / 2, 0, 1], ![1, 1 / 2, 1]}
/-- Definitional equality for `lemma3Polytope`. -/
lemma lemma3Polytope_def :
    lemma3Polytope = convexHull ℝ {![0, 0, 0], ![1, 0, 0], ![0, 1, 1], ![1, 1, 1],
      ![0, 0, 1 / 2], ![1 / 2, 0, 1], ![1, 1 / 2, 1]} := rfl

private lemma lemma3Polytope_eq_bccSepPolytope :
    lemma3Polytope = bccSepPolytope 3 2 (by decide) := by
  rw [lemma3Polytope_def, bccSepPolytope]; congr 1; ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union, bccSepBinaryGens,
    mem_zeroOnePoints_iff, Set.mem_range]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · left; refine ⟨fun i ↦ ?_, rfl⟩; fin_cases i <;> simp
    · left; refine ⟨fun i ↦ ?_, rfl⟩; fin_cases i <;> simp
    · left; refine ⟨fun i ↦ ?_, rfl⟩; fin_cases i <;> simp
    · left; refine ⟨fun i ↦ ?_, rfl⟩; fin_cases i <;> simp
    · right; refine ⟨2, funext fun i ↦ ?_⟩; fin_cases i <;> simp [bccSepFracPoint]
    · right; refine ⟨0, funext fun i ↦ ?_⟩; fin_cases i <;> simp [bccSepFracPoint]
    · right; refine ⟨1, funext fun i ↦ ?_⟩; fin_cases i <;> simp [bccSepFracPoint]
  · rintro (⟨hx01, hx12⟩ | ⟨j, rfl⟩)
    · have h2 : x 2 = x 1 := hx12.symm
      rcases hx01 0 with h0 | h0 <;> rcases hx01 1 with h1 | h1
      · left; ext i; fin_cases i <;> simp [h0, h1, h2]
      · right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
      · right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
      · right; right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
    · fin_cases j
      · right; right; right; right; right; left; ext i; fin_cases i <;> simp [bccSepFracPoint]
      · right; right; right; right; right; right; ext i; fin_cases i <;> simp [bccSepFracPoint]
      · right; right; right; right; left; ext i; fin_cases i <;> simp [bccSepFracPoint]

/-- `lemma3Polytope` is a convex polytope in `Fin 3 → ℝ`. -/
theorem isPolytope_lemma3Polytope : Convex.IsPolytope lemma3Polytope :=
  lemma3Polytope_eq_bccSepPolytope ▸ isPolytope_bccSepPolytope (by decide)
/-- `lemma3Polytope` is contained in `unitCube (Fin 3)`. -/
theorem lemma3Polytope_subset_unitCube : lemma3Polytope ⊆ unitCube (Fin 3) :=
  lemma3Polytope_eq_bccSepPolytope ▸ bccSepPolytope_subset_unitCube (by decide)
/-- On `lemma3Polytope`, the height-`2` branch-and-bound operator recovers the integer hull. -/
theorem heightOp_two_lemma3Polytope_eq_integerHull :
    heightOp 2 lemma3Polytope = integerHull lemma3Polytope :=
  lemma3Polytope_eq_bccSepPolytope ▸
    (heightOp_bccSepPolytope_eq_integerHull (by decide) (by decide)).1
/-- On `lemma3Polytope`, $T^2(P) \subsetneq B^2(P)$ holds strictly. -/
theorem heightOp_two_lemma3Polytope_ssubset_bccOp :
    heightOp 2 lemma3Polytope ⊂ bccOp 2 lemma3Polytope :=
  lemma3Polytope_eq_bccSepPolytope ▸
    heightOp_bccSepPolytope_ssubset_bccOp (by decide) (by decide)

/-- **Existential strict separation $T^k(P) \subsetneq B^k(P)$ for all intermediate levels**:
for every dimension `n` and every level `k` satisfying `2 ≤ k ≤ n - 1` (i.e. all `n ≥ 3` and
`2 ≤ k ≤ n - 1`), there exists a convex polytope `P ⊆ unitCube (Fin n)` such that
`heightOp k P = integerHull P` and `heightOp k P ⊂ bccOp k P`. -/
theorem exists_polytope_heightOp_strictSubset_bccOp {n k : ℕ} (hk₂ : 2 ≤ k) (hkn : k ≤ n - 1) :
    ∃ P ⊆ unitCube (Fin n), Convex.IsPolytope P ∧
      heightOp k P = integerHull P ∧ heightOp k P ⊂ bccOp k P := by
  have hk : k < n := by omega
  exact ⟨bccSepPolytope n k hk, bccSepPolytope_subset_unitCube hk, isPolytope_bccSepPolytope hk,
    (heightOp_bccSepPolytope_eq_integerHull hk₂ hk).1,
    heightOp_bccSepPolytope_ssubset_bccOp hk₂ hk⟩

/-! ### Strong separation $P_I = L^2(P) \subsetneq T^{n-1}(P)$ and $L^k(P) \subsetneq T^k(P)$ -/

/-- Explicit polytope in `[0, 1]^n` satisfying $P_I = L^2(P) \subsetneq T^{n-1}(P)$:
`conv ({z ∈ {0,1}^n | z 0 = 0} ∪ {(1/2) e_0} ∪ {e_0 + (1/2) e_j | j ≠ 0})`. -/
noncomputable def remark6Polytope (n : ℕ) [NeZero n] : Set (Fin n → ℝ) :=
  convexHull ℝ ({z ∈ zeroOnePoints (Fin n) | z 0 = 0} ∪
    {Pi.single (0 : Fin n) (1 / 2 : ℝ)} ∪
    {x | ∃ j : Fin n, j ≠ 0 ∧ x = Pi.single 0 1 + Pi.single j (1 / 2)})
/-- Definitional equality for `remark6Polytope`. -/
lemma remark6Polytope_def (n : ℕ) [NeZero n] :
    remark6Polytope n = convexHull ℝ ({z ∈ zeroOnePoints (Fin n) | z 0 = 0} ∪
      {Pi.single (0 : Fin n) (1 / 2 : ℝ)} ∪
      {x | ∃ j : Fin n, j ≠ 0 ∧ x = Pi.single 0 1 + Pi.single j (1 / 2)}) := rfl

private noncomputable def remark6Gens (n : ℕ) [NeZero n] : Set (Fin n → ℝ) :=
  {z ∈ zeroOnePoints (Fin n) | z 0 = 0} ∪
    {Pi.single (0 : Fin n) (1 / 2 : ℝ)} ∪
    {x | ∃ j : Fin n, j ≠ 0 ∧ x = Pi.single 0 1 + Pi.single j (1 / 2)}

private lemma remark6Polytope_eq_convexHull_gens (n : ℕ) [NeZero n] :
    remark6Polytope n = convexHull ℝ (remark6Gens n) := rfl

private lemma remark6Gens_subset_unitCube (n : ℕ) [NeZero n] :
    remark6Gens n ⊆ unitCube (Fin n) := by
  rintro x ((hx01 | rfl) | ⟨j, hj0, rfl⟩)
  · exact zeroOnePoints_subset_unitCube (Fin n) hx01.1
  · rw [mem_unitCube_iff]; intro i; by_cases hi : i = 0
    · subst hi; simp; norm_num
    · simp [Pi.single_eq_of_ne hi]
  · rw [mem_unitCube_iff]; intro i; by_cases hi0 : i = 0
    · subst hi0; simp [Pi.single_eq_of_ne hj0.symm]
    · by_cases hij : i = j
      · subst hij; simp [Pi.single_eq_of_ne hj0]; norm_num
      · simp [Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hij]

/-- `remark6Polytope n` is a convex polytope in `Fin n → ℝ`. -/
theorem isPolytope_remark6Polytope (n : ℕ) [NeZero n] : Convex.IsPolytope (remark6Polytope n) := by
  have hB0_fin : ({z ∈ zeroOnePoints (Fin n) | z 0 = 0}).Finite :=
    (finite_zeroOnePoints (Fin n)).subset fun _ hx ↦ hx.1
  have hfrac_fin :
      ({x : Fin n → ℝ | ∃ j : Fin n, j ≠ 0 ∧ x = Pi.single 0 1 + Pi.single j (1 / 2)}).Finite :=
    (Set.finite_range fun j : {j : Fin n // j ≠ 0} ↦
      Pi.single (0 : Fin n) (1 : ℝ) + Pi.single j.1 (1 / 2)).subset
      fun _ ⟨j, hj0, hxj⟩ ↦ ⟨⟨j, hj0⟩, hxj.symm⟩
  have hfin : (remark6Gens n).Finite :=
    (hB0_fin.union (Set.finite_singleton _)).union hfrac_fin
  rw [remark6Polytope_eq_convexHull_gens]
  exact Convex.isPolytope_iff.mpr ⟨hfin.toFinset, by simp⟩

/-- `remark6Polytope n` is contained in `unitCube (Fin n)`. -/
theorem remark6Polytope_subset_unitCube (n : ℕ) [NeZero n] :
    remark6Polytope n ⊆ unitCube (Fin n) :=
  convexHull_min (remark6Gens_subset_unitCube n) (convex_unitCube (Fin n))

private lemma remark6Polytope_inter_zero (n : ℕ) [NeZero n] :
    remark6Polytope n ∩ {x | x 0 = 0} =
      convexHull ℝ {z ∈ zeroOnePoints (Fin n) | z 0 = 0} := by
  have hatom := (BBTree.branch (0 : Fin n) .leaf .leaf).atom_convexHull_eq
    (remark6Gens_subset_unitCube n) [false]
  simp only [BBTree.atom_branch_false, BBTree.atom_leaf, BBTree.constraintRegion_branch_false,
    BBTree.constraintRegion_leaf, Set.inter_univ] at hatom
  rw [remark6Polytope_eq_convexHull_gens, hatom]; congr 1; ext x
  simp only [Set.mem_inter_iff, remark6Gens, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_ofPred_eq]
  refine ⟨?_, fun hx ↦ ⟨Or.inl (Or.inl hx), hx.2⟩⟩
  rintro ⟨(hx | rfl) | ⟨j, hj0, rfl⟩, hx0⟩
  · exact hx
  · norm_num at hx0
  · simp [Pi.single_eq_of_ne hj0.symm] at hx0

private lemma remark6Polytope_inter_one (n : ℕ) [NeZero n] :
    remark6Polytope n ∩ {x | x 0 = 1} =
      convexHull ℝ {x : Fin n → ℝ | ∃ j : Fin n, j ≠ 0 ∧
        x = Pi.single 0 1 + Pi.single j (1 / 2)} := by
  have hatom := (BBTree.branch (0 : Fin n) .leaf .leaf).atom_convexHull_eq
    (remark6Gens_subset_unitCube n) [true]
  simp only [BBTree.atom_branch_true, BBTree.atom_leaf, BBTree.constraintRegion_branch_true,
    BBTree.constraintRegion_leaf, Set.inter_univ] at hatom
  rw [remark6Polytope_eq_convexHull_gens, hatom]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, remark6Gens, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨j, hj0, hxj⟩ ↦
    ⟨Or.inr ⟨j, hj0, hxj⟩, by subst hxj; simp [Pi.single_eq_of_ne hj0.symm]⟩⟩
  rintro ⟨(hx | rfl) | hfrac, hx1⟩
  · linarith [hx.2]
  · norm_num at hx1
  · exact hfrac

private lemma remark6Polytope_inter_one_bounds {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : x ∈ remark6Polytope n ∩ {x | x 0 = 1}) :
    (∀ i : Fin n, i ≠ 0 → x i ≤ 1 / 2) ∧ ∑ i ∈ Finset.univ.erase 0, x i = 1 / 2 := by
  rw [remark6Polytope_inter_one] at hx
  refine ⟨fun i hi0 ↦ ?_, ?_⟩
  · change x ∈ {y : Fin n → ℝ | y i ≤ 1 / 2}
    refine convexHull_min ?_ (fun a ha b hb u v hu hv huv ↦ ?_) hx
    · rintro y ⟨j, -, rfl⟩
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.single_eq_of_ne hi0, zero_add]
      by_cases hij : i = j <;> simp [hij]
    · simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢
      nlinarith
  · change x ∈ {y : Fin n → ℝ | ∑ i ∈ Finset.univ.erase 0, y i = 1 / 2}
    refine convexHull_min ?_ (fun a ha b hb u v _ _ huv ↦ ?_) hx
    · rintro y ⟨j, hj0, rfl⟩
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib]
      have hj_mem : j ∈ (Finset.univ : Finset (Fin n)).erase 0 :=
        Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩
      have hsum0 : ∑ i ∈ Finset.univ.erase 0, (Pi.single 0 (1 : ℝ) : Fin n → ℝ) i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1 _
      have hsumj : ∑ i ∈ Finset.univ.erase 0, (Pi.single j (1 / 2 : ℝ) : Fin n → ℝ) i = 1 / 2 := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; exact Pi.single_eq_of_ne hij _
        · intro hj; exact False.elim (hj hj_mem)
      rw [hsum0, hsumj, zero_add]
    · simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum] at ha hb ⊢
      rw [ha, hb]; linarith

/-- The integer hull of `remark6Polytope n` is `convexHull ℝ {z ∈ zeroOnePoints (Fin n) | z 0 = 0}`.
-/
theorem integerHull_remark6Polytope (n : ℕ) [NeZero n] :
    integerHull (remark6Polytope n) =
      convexHull ℝ {z ∈ zeroOnePoints (Fin n) | z 0 = 0} := by
  rw [integerHull_eq_convexHull_inter_zeroOnePoints (remark6Polytope_subset_unitCube n)]
  refine Set.Subset.antisymm (convexHull_mono ?_)
    (convexHull_mono fun z hz ↦
      ⟨subset_convexHull ℝ (remark6Gens n) (Or.inl (Or.inl hz)), hz.1⟩)
  rintro z ⟨hzP, hz01⟩
  refine ⟨hz01, ?_⟩
  rcases hz01 0 with hz0 | hz1
  · exact hz0
  · exfalso
    obtain ⟨hle, hsum⟩ := remark6Polytope_inter_one_bounds ⟨hzP, hz1⟩
    have hall0 : ∀ i ∈ (Finset.univ : Finset (Fin n)).erase 0, z i = 0 := by
      intro i hi
      have hi0 := (Finset.mem_erase.mp hi).1
      rcases hz01 i with h0 | h1
      · exact h0
      · linarith [hle i hi0]
    have hsum0 := Finset.sum_eq_zero hall0
    linarith

/-- Two rounds of canonical lift-and-project recover the integer hull of `remark6Polytope n`. -/
theorem iteratedLiftAndProject_two_remark6Polytope (n : ℕ) [NeZero n] :
    iteratedLiftAndProject 2 (remark6Polytope n) = integerHull (remark6Polytope n) := by
  have : Nonempty (Fin n) := ⟨0⟩
  refine Set.Subset.antisymm ?_
    (integerHull_subset_iteratedLiftAndProject (remark6Polytope_subset_unitCube n)
      (Or.inl (by decide)))
  intro x hx
  rw [iteratedLiftAndProject_succ_eq_iInter (remark6Polytope_subset_unitCube n) 1,
    Set.mem_iInter] at hx
  have hx0 := hx 0
  have hL0 : iteratedLiftAndProject 1 (remark6Polytope n ∩ {x | x 0 = 0}) ⊆
      integerHull (remark6Polytope n) := by
    rw [remark6Polytope_inter_zero, ← integerHull_remark6Polytope]
    exact iteratedLiftAndProject_subset_of_convex 1 (convex_integerHull _)
  have hL1 : iteratedLiftAndProject 1 (remark6Polytope n ∩ {x | x 0 = 1}) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
    rw [iteratedLiftAndProject_one] at hy
    have hyP1 : y ∈ remark6Polytope n ∩ {x | x 0 = 1} :=
      liftAndProject_subset_of_convex
        ((isPolytope_remark6Polytope n).convex.inter
          ((convex_singleton 1).linear_preimage (LinearMap.proj 0))) hy
    obtain ⟨_, hsum⟩ := remark6Polytope_inter_one_bounds hyP1
    have hy_zero : ∀ j ∈ (Finset.univ : Finset (Fin n)).erase 0, y j = 0 := by
      intro j hj
      have hj0 := (Finset.mem_erase.mp hj).1
      have hyj := mem_liftAndProject_iff.mp hy j
      have hemp : (remark6Polytope n ∩ {x | x 0 = 1}) ∩ {x | x j = 1} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun w ⟨hw1, hwj⟩ ↦ by
          have := (remark6Polytope_inter_one_bounds hw1).1 j hj0
          change w j = 1 at hwj
          linarith
      rw [hemp, Set.union_empty] at hyj
      exact convexHull_min Set.inter_subset_right
        ((convex_singleton 0).linear_preimage (LinearMap.proj j)) hyj
    have hsum0 := Finset.sum_eq_zero hy_zero
    linarith
  rw [hL1, Set.union_empty] at hx0
  exact convexHull_min hL0 (convex_integerHull _) hx0

/-- On `remark6Polytope n`, the explicit fractional vector `(1/4, 1/2, ..., 1/2)` belongs to
`heightOp (n - 1) (remark6Polytope n)` but not to `integerHull (remark6Polytope n)`. -/
theorem quarter_mem_heightOp_remark6Polytope (n : ℕ) [NeZero n] :
    (fun i : Fin n ↦ if i = 0 then (1 / 4 : ℝ) else 1 / 2) ∈
      heightOp (n - 1) (remark6Polytope n) \ integerHull (remark6Polytope n) := by
  let P := remark6Polytope n
  let xbar : Fin n → ℝ := fun i ↦ if i = 0 then 1 / 4 else 1 / 2
  refine ⟨mem_heightOp_iff_forall_isSimple.mpr fun T hTs hTh ↦ ?_, ?_⟩
  · change xbar ∈ T.hull P
    let e₀ : Fin n → ℝ := Pi.single 0 1
    have he₀_01 : e₀ ∈ zeroOnePoints (Fin n) := by
      intro i; by_cases hi : i = 0 <;> [right; left] <;> simp [e₀, hi]
    let v := T.leafOfPoint e₀
    have hv_leaves : v ∈ T.leaves := T.leafOfPoint_mem_leaves e₀
    have he₀_reg : e₀ ∈ T.constraintRegion v := T.mem_constraintRegion_leafOfPoint he₀_01
    let used : Finset (Fin n) := ((T.constraints v).map Prod.fst).toFinset
    have hused_card : used.card < Fintype.card (Fin n) := by
      rw [List.toFinset_card_of_nodup (hTs.nodup_constraints_fst v), List.length_map,
        Fintype.card_fin]
      have hle : (T.constraints v).length ≤ n - 1 := (T.nodeHeight_le_height v).trans hTh
      have hn_pos : 0 < n := NeZero.pos n
      omega
    have hsdiff_pos : 0 < (Finset.univ \ used).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; omega
    obtain ⟨i₀, hi₀_mem⟩ := Finset.card_pos.mp hsdiff_pos
    have hi₀_not : i₀ ∉ used := (Finset.mem_sdiff.mp hi₀_mem).2
    have hi₀_unfixed : ∀ jb ∈ T.constraints v, jb.1 ≠ i₀ := fun jb hjb heq ↦
      hi₀_not (List.mem_toFinset.mpr (List.mem_map.mpr ⟨jb, hjb, heq⟩))
    have hB0_hull : ∀ z : Fin n → ℝ, z ∈ zeroOnePoints (Fin n) → z 0 = 0 → z ∈ T.hull P :=
      fun z hz01 hz0 ↦ T.integerHull_subset_hull (remark6Polytope_subset_unitCube n)
        (integerHull_remark6Polytope n ▸
          subset_convexHull ℝ {z ∈ zeroOnePoints (Fin n) | z 0 = 0} ⟨hz01, hz0⟩)
    let zc : Fin n → ℝ := fun i ↦ if i = 0 then 0 else 1
    have hzc : zc ∈ T.hull P := hB0_hull zc
      (fun i ↦ by by_cases hi : i = 0 <;> [left; right] <;> simp [zc, hi]) (by simp [zc])
    by_cases hi₀0 : i₀ = 0
    · let r : Fin n → ℝ := Pi.single 0 (1 / 2)
      have hr_P : r ∈ P := subset_convexHull ℝ (remark6Gens n) (Or.inl (Or.inr rfl))
      have hr_atom : r ∈ T.atom P v := by
        refine ⟨hr_P, fun jb hjb ↦ ?_⟩
        have hjb0 : jb.1 ≠ 0 := hi₀0 ▸ hi₀_unfixed jb hjb
        have he₀_jb := he₀_reg jb hjb
        simp only [e₀, Pi.single_eq_of_ne hjb0] at he₀_jb
        simp [r, Pi.single_eq_of_ne hjb0, ← he₀_jb]
      have hr_hull : r ∈ T.hull P :=
        subset_convexHull ℝ _ (Set.mem_iUnion₂.mpr ⟨v, hv_leaves, hr_atom⟩)
      have hcomb : (1 / 2 : ℝ) • zc + (1 / 2 : ℝ) • r = xbar := by
        ext i
        by_cases hi : i = 0
        · subst hi; simp [zc, r, xbar]; norm_num
        · simp [zc, r, xbar, hi]
      rw [← hcomb]
      exact (T.convex_hull P) hzc hr_hull (by norm_num) (by norm_num) (by norm_num)
    · let r : Fin n → ℝ := Pi.single 0 1 + Pi.single i₀ (1 / 2)
      have hr_P : r ∈ P := subset_convexHull ℝ (remark6Gens n) (Or.inr ⟨i₀, hi₀0, rfl⟩)
      have hr_atom : r ∈ T.atom P v := by
        refine ⟨hr_P, fun jb hjb ↦ ?_⟩
        have hjb_ne : jb.1 ≠ i₀ := hi₀_unfixed jb hjb
        have he₀_jb := he₀_reg jb hjb
        simp [r, e₀, Pi.single_eq_of_ne hjb_ne, ← he₀_jb]
      have hr_hull : r ∈ T.hull P :=
        subset_convexHull ℝ _ (Set.mem_iUnion₂.mpr ⟨v, hv_leaves, hr_atom⟩)
      let za : Fin n → ℝ := 0
      let zb : Fin n → ℝ := fun i ↦ if i = 0 ∨ i = i₀ then 0 else 1
      have hza : za ∈ T.hull P := hB0_hull za (zero_mem_zeroOnePoints _) rfl
      have hzb : zb ∈ T.hull P := hB0_hull zb
        (fun i ↦ by by_cases hi : i = 0 ∨ i = i₀ <;> [left; right] <;> simp [zb, hi])
        (by simp [zb])
      let w : Fin n → ℝ := (1 / 4 : ℝ) • zb + (3 / 4 : ℝ) • zc
      have hw : w ∈ T.hull P :=
        (T.convex_hull P) hzb hzc (by norm_num) (by norm_num) (by norm_num)
      let q : Fin n → ℝ := (1 / 3 : ℝ) • za + (2 / 3 : ℝ) • w
      have hq : q ∈ T.hull P :=
        (T.convex_hull P) hza hw (by norm_num) (by norm_num) (by norm_num)
      have hcomb : (3 / 4 : ℝ) • q + (1 / 4 : ℝ) • r = xbar := by
        ext i
        by_cases hi0 : i = 0
        · subst hi0; simp [q, w, za, zb, zc, r, xbar, Pi.single_eq_of_ne (Ne.symm hi₀0)]
        · by_cases hii₀ : i = i₀
          · subst hii₀; simp [q, w, za, zb, zc, r, xbar, hi0]; norm_num
          · simp [q, w, za, zb, zc, r, xbar, hi0, hii₀]; norm_num
      rw [← hcomb]
      exact (T.convex_hull P) hq hr_hull (by norm_num) (by norm_num) (by norm_num)
  · rw [integerHull_remark6Polytope]
    intro hx_int
    have hx0 : xbar ∈ {x : Fin n → ℝ | x 0 = 0} :=
      convexHull_min (s := {z ∈ zeroOnePoints (Fin n) | z 0 = 0}) (fun _ hz ↦ hz.2)
        ((convex_singleton 0).linear_preimage (LinearMap.proj 0)) hx_int
    change xbar 0 = 0 at hx0
    simp [xbar] at hx0

/-- On `remark6Polytope n`, $L^2(P) = P_I \subsetneq T^{n-1}(P)$ holds strictly. -/
theorem iteratedLiftAndProject_two_ssubset_heightOp_remark6Polytope (n : ℕ) [NeZero n] :
    iteratedLiftAndProject 2 (remark6Polytope n) ⊂ heightOp (n - 1) (remark6Polytope n) := by
  rw [iteratedLiftAndProject_two_remark6Polytope]
  obtain ⟨hmem, hnot⟩ := quarter_mem_heightOp_remark6Polytope n
  exact lt_iff_le_not_ge.mpr ⟨integerHull_subset_heightOp _ (remark6Polytope_subset_unitCube n),
    fun hsub ↦ hnot (hsub hmem)⟩

/-- **Strong separation between two rounds of canonical lift-and-project and height `n - 1`
branch-and-bound**: for every `n ≥ 1` (in particular for all `n ≥ 3`), there exists a convex
polytope `P ⊆ unitCube (Fin n)` such that `integerHull P = iteratedLiftAndProject 2 P` and
`iteratedLiftAndProject 2 P ⊂ heightOp (n - 1) P`. -/
theorem exists_polytope_lp_two_strictSubset_heightOp_pred {n : ℕ} (hn : 1 ≤ n) :
    ∃ P ⊆ unitCube (Fin n), Convex.IsPolytope P ∧ integerHull P = iteratedLiftAndProject 2 P ∧
      iteratedLiftAndProject 2 P ⊂ heightOp (n - 1) P := by
  let _ : NeZero n := ⟨by omega⟩
  exact ⟨remark6Polytope n, remark6Polytope_subset_unitCube n, isPolytope_remark6Polytope n,
    (iteratedLiftAndProject_two_remark6Polytope n).symm,
    iteratedLiftAndProject_two_ssubset_heightOp_remark6Polytope n⟩

/-- **Existential strict separation $L^k(P) \subsetneq T^k(P)$ for all intermediate levels**:
for every dimension `n` and every level `k` satisfying `2 ≤ k ≤ n - 1` (i.e. all `n ≥ 3` and
`2 ≤ k ≤ n - 1`), there exists a convex polytope `P ⊆ unitCube (Fin n)` such that
`integerHull P = iteratedLiftAndProject k P` and `iteratedLiftAndProject k P ⊂ heightOp k P`. -/
theorem exists_polytope_lp_strictSubset_heightOp {n k : ℕ} (hk₂ : 2 ≤ k) (hkn : k ≤ n - 1) :
    ∃ P ⊆ unitCube (Fin n), Convex.IsPolytope P ∧ integerHull P = iteratedLiftAndProject k P ∧
      iteratedLiftAndProject k P ⊂ heightOp k P := by
  let _ : NeZero n := ⟨by omega⟩; have hne : Nonempty (Fin n) := ⟨0⟩
  let P := remark6Polytope n
  have hLP_k : iteratedLiftAndProject k P = integerHull P :=
    Set.Subset.antisymm
      ((iteratedLiftAndProject_antitone_level (isPolytope_remark6Polytope n).convex hk₂).trans_eq
        (iteratedLiftAndProject_two_remark6Polytope n))
      (integerHull_subset_iteratedLiftAndProject (remark6Polytope_subset_unitCube n)
        (Or.inl (by omega)))
  obtain ⟨hmem, hnot⟩ := quarter_mem_heightOp_remark6Polytope n
  have hmem_k := heightOp_antitone_level hkn P hmem
  refine ⟨P, remark6Polytope_subset_unitCube n, isPolytope_remark6Polytope n, hLP_k.symm, ?_⟩
  rw [hLP_k]; exact lt_iff_le_not_ge.mpr
    ⟨integerHull_subset_heightOp k (remark6Polytope_subset_unitCube n),
      fun hsub ↦ hnot (by simpa using hsub hmem_k)⟩

/-! ### Sherali–Adams domination over bounded-height branch-and-bound formulations -/

/-- Level-`k` Sherali–Adams is contained in the height-`k` branch-and-bound operator on
`cubePolytope A b`: $SA^k(P) \subseteq T^k(P)$. -/
theorem sheraliAdams_subset_heightOp {m n : Type*} [Fintype n] [DecidableEq n] (k : ℕ)
    (A : Matrix m n ℝ) (b : m → ℝ) :
    sheraliAdams k A b ⊆ heightOp k (cubePolytope A b) := by
  by_cases hn : Nonempty n
  · exact (sheraliAdams_subset_iteratedLiftAndProject k A b).trans
      (iteratedLiftAndProject_subset_heightOp k (cubePolytope_subset_unitCube A b))
  · rw [not_nonempty_iff] at hn; intro x hx
    have hx_cube : x ∈ cubePolytope A b :=
      sheraliAdams_zero_eq_cubePolytope A b ▸ sheraliAdams_antitone_level (Nat.zero_le k) hx
    exact integerHull_subset_heightOp k (cubePolytope_subset_unitCube A b)
      (inter_intPoints_subset_integerHull _ ⟨hx_cube, mem_intPoints_iff.mpr fun i ↦ hn.elim i⟩)

/-- Full five-stage hierarchy squeeze on `cubePolytope A b` for `k ≤ Fintype.card n`:
$P_I \subseteq SA^k(P) \subseteq L^k(P) \subseteq T^k(P) \subseteq B^k(P) \subseteq P$. -/
theorem sheraliAdams_heightOp_chain {m n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (hk : k ≤ Fintype.card n) (A : Matrix m n ℝ) (b : m → ℝ) :
    integerHull (cubePolytope A b) ⊆ sheraliAdams k A b ∧
      sheraliAdams k A b ⊆ iteratedLiftAndProject k (cubePolytope A b) ∧
      iteratedLiftAndProject k (cubePolytope A b) ⊆ heightOp k (cubePolytope A b) ∧
      heightOp k (cubePolytope A b) ⊆ bccOp k (cubePolytope A b) ∧
      bccOp k (cubePolytope A b) ⊆ cubePolytope A b :=
  ⟨integerHull_subset_sheraliAdams k A b, sheraliAdams_subset_iteratedLiftAndProject k A b,
    iteratedLiftAndProject_subset_heightOp_of_le_card hk (cubePolytope_subset_unitCube A b),
    heightOp_subset_bccOp k (cubePolytope A b), bccOp_subset_of_convex hk (convex_cubePolytope A b)⟩

/-- **Sherali–Adams domination over short branch-and-bound trees (setwise form)**: for every tree
`T ∈ boundedHeightTrees n k`, level-`k` Sherali–Adams satisfies
`sheraliAdams k A b ⊆ T.hull (cubePolytope A b)`. -/
theorem sheraliAdams_subset_hull_of_height_le {m n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (A : Matrix m n ℝ) (b : m → ℝ) {T : BBTree n} (hT : T ∈ boundedHeightTrees n k) :
    sheraliAdams k A b ⊆ T.hull (cubePolytope A b) :=
  fun _ hx ↦ mem_heightOp_iff.mp (sheraliAdams_subset_heightOp k A b hx) T hT

private lemma bddAbove_dotProduct_image_of_subset_unitCube {n : Type*} [Fintype n]
    {Q : Set (n → ℝ)} (hQ : Q ⊆ unitCube n) (c : n → ℝ) :
    BddAbove ((fun x ↦ c ⬝ᵥ x) '' Q) := by
  refine ⟨∑ i : n, max (c i) 0, ?_⟩; rintro _ ⟨x, hxQ, rfl⟩
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨hx0, hx1⟩ := mem_unitCube_iff.mp (hQ hxQ) i
  rcases le_or_gt (c i) 0 with hci | hci
  · exact (mul_nonpos_of_nonpos_of_nonneg hci hx0).trans (le_max_right _ _)
  · exact (mul_le_of_le_one_right hci.le hx1).trans (le_max_left _ _)

/-- **Sherali–Adams domination over short branch-and-bound trees (linear objective form)**: if
`T ∈ boundedHeightTrees n k` and `sheraliAdams k A b` is nonempty, then for every objective vector
`c : n → ℝ`, the supremum of `c ⬝ᵥ x` over `sheraliAdams k A b` does not exceed its supremum over
`T.hull (cubePolytope A b)`. -/
theorem sSup_dotProduct_sheraliAdams_le_hull {m n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (A : Matrix m n ℝ) (b : m → ℝ) {T : BBTree n} (hT : T ∈ boundedHeightTrees n k) (c : n → ℝ)
    (hne : (sheraliAdams k A b).Nonempty) :
    sSup ((fun x ↦ c ⬝ᵥ x) '' sheraliAdams k A b) ≤
      sSup ((fun x ↦ c ⬝ᵥ x) '' T.hull (cubePolytope A b)) :=
  csSup_le_csSup (bddAbove_dotProduct_image_of_subset_unitCube
      ((T.hull_subset (convex_cubePolytope A b)).trans (cubePolytope_subset_unitCube A b)) c)
    (hne.image _) (Set.image_mono (sheraliAdams_subset_hull_of_height_le A b hT))

/-- **Extended-formulation objective bound comparing level-`k` Sherali–Adams with any height-`≤ k`
branch-and-bound formulation**: if `(A_SA, B_SA, b_SA)` is an extended formulation of
`sheraliAdams k A b` and `(A_BB, B_BB, b_BB)` is an extended formulation of
`T.hull (cubePolytope A b)` with `T ∈ boundedHeightTrees n k` and `(sheraliAdams k A b).Nonempty`,
then `max {c ⬝ᵥ x : (x, y) ∈ Q_SA} ≤ max {c ⬝ᵥ x : (x, y) ∈ Q_BB}`. -/
theorem sSup_extendedFormulation_sheraliAdams_le_bb {m n r_SA p_SA r_BB p_BB : Type*}
    [Fintype n] [DecidableEq n] [Fintype p_SA] [Fintype p_BB] {k : ℕ}
    (A : Matrix m n ℝ) (b : m → ℝ) {T : BBTree n} (hT : T ∈ boundedHeightTrees n k)
    {A_SA : Matrix r_SA n ℝ} {B_SA : Matrix r_SA p_SA ℝ} {b_SA : r_SA → ℝ}
    (hEF_SA : IsExtendedFormulation A_SA B_SA b_SA (sheraliAdams k A b))
    {A_BB : Matrix r_BB n ℝ} {B_BB : Matrix r_BB p_BB ℝ} {b_BB : r_BB → ℝ}
    (hEF_BB : IsExtendedFormulation A_BB B_BB b_BB (T.hull (cubePolytope A b)))
    (c : n → ℝ) (hne : (sheraliAdams k A b).Nonempty) :
    sSup ((fun xy ↦ c ⬝ᵥ xy.1) '' extendedFormulationSet A_SA B_SA b_SA) ≤
      sSup ((fun xy ↦ c ⬝ᵥ xy.1) '' extendedFormulationSet A_BB B_BB b_BB) := by
  have himg_SA : (fun xy : (n → ℝ) × (p_SA → ℝ) ↦ c ⬝ᵥ xy.1) ''
      extendedFormulationSet A_SA B_SA b_SA = (fun x ↦ c ⬝ᵥ x) '' sheraliAdams k A b := by
    rw [← hEF_SA, Set.image_image]
  have himg_BB : (fun xy : (n → ℝ) × (p_BB → ℝ) ↦ c ⬝ᵥ xy.1) ''
      extendedFormulationSet A_BB B_BB b_BB =
      (fun x ↦ c ⬝ᵥ x) '' T.hull (cubePolytope A b) := by rw [← hEF_BB, Set.image_image]
  rw [himg_SA, himg_BB]; exact sSup_dotProduct_sheraliAdams_le_hull A b hT c hne

/-! ### Linear-height separations, combined main theorem, and skewed $k$-tree incomparability -/

/-- Every tree of height at most `k` has at most `2 ^ k` leaves:
`boundedHeightTrees n k ⊆ boundedLeafTrees n (2 ^ k)`. -/
theorem boundedHeightTrees_subset_boundedLeafTrees (n : Type*) (k : ℕ) :
    boundedHeightTrees n k ⊆ boundedLeafTrees n (2 ^ k) :=
  fun T hT ↦ T.leafCount_le_two_pow_height.trans (Nat.pow_le_pow_right (by decide) hT)

/-- **Linear-height separation between two-round canonical lift-and-project and bounded-height
branch-and-bound**: for every `n : ℕ` with `6 ∣ (n - 1)`, there exists a convex polytope
`P ⊆ unitCube (Fin n)` such that `integerHull P = iteratedLiftAndProject 2 P` and
`iteratedLiftAndProject 2 P ⊂ heightOp ((n - 1) / 6) P`. -/
theorem exists_polytope_lp_two_strictSubset_heightOp_div_six {n : ℕ}
    (hn : (6 : ℤ) ∣ ((n : ℤ) - 1)) :
    ∃ P : Set (Fin n → ℝ), P ⊆ unitCube (Fin n) ∧ Convex.IsPolytope P ∧
      integerHull P = iteratedLiftAndProject 2 P ∧
      iteratedLiftAndProject 2 P ⊂ heightOp ((n - 1) / 6) P := by
  obtain ⟨P, hP_cube, hP_poly, hPI_eq, hssub⟩ :=
    exists_polytope_lp_two_strictSubset_boundedLeafTrees hn
  exact ⟨P, hP_cube, hP_poly, hPI_eq, ssubset_of_ssubset_of_subset hssub
    (Set.biInter_subset_biInter_left (boundedHeightTrees_subset_boundedLeafTrees (Fin n) _))⟩

/-- **Linear-level separation between two-round canonical lift-and-project and
Balas–Ceria–Cornuéjols sequential convexification**: for every `n : ℕ` with `6 ∣ (n - 1)`, there
exists a convex polytope `P ⊆ unitCube (Fin n)` such that
`integerHull P = iteratedLiftAndProject 2 P` and
`iteratedLiftAndProject 2 P ⊂ bccOp ((n - 1) / 6) P`. -/
theorem exists_polytope_lp_two_strictSubset_bccOp_div_six {n : ℕ}
    (hn : (6 : ℤ) ∣ ((n : ℤ) - 1)) :
    ∃ P : Set (Fin n → ℝ), P ⊆ unitCube (Fin n) ∧ Convex.IsPolytope P ∧
      integerHull P = iteratedLiftAndProject 2 P ∧
      iteratedLiftAndProject 2 P ⊂ bccOp ((n - 1) / 6) P := by
  obtain ⟨P, hP_cube, hP_poly, hPI_eq, hssub⟩ :=
    exists_polytope_lp_two_strictSubset_heightOp_div_six hn
  exact ⟨P, hP_cube, hP_poly, hPI_eq,
    ssubset_of_ssubset_of_subset hssub (heightOp_subset_bccOp _ P)⟩

/-- **Main bounded-height squeeze and separation theorem**: in dimension `n`,
(1) `iteratedLiftAndProject k P ⊆ heightOp k P ⊆ bccOp k P` holds universally for all `k ≤ n` and
all `P ⊆ unitCube (Fin n)`;
(2) for every intermediate level `2 ≤ k ≤ n - 1`, there exist convex polytopes `P, Q ⊆ [0, 1]^n`
witnessing `iteratedLiftAndProject k P ⊂ heightOp k P` and `heightOp k Q ⊂ bccOp k Q`; and
(3) whenever `6 ∣ (n - 1)`, there exists a convex polytope `P ⊆ [0, 1]^n` with
`integerHull P = iteratedLiftAndProject 2 P ⊂ heightOp ((n - 1) / 6) P`. -/
theorem bounded_height_main (n : ℕ) :
    (∀ {k : ℕ}, k ≤ n → ∀ {P : Set (Fin n → ℝ)}, P ⊆ unitCube (Fin n) →
      iteratedLiftAndProject k P ⊆ heightOp k P ∧ heightOp k P ⊆ bccOp k P) ∧
    (∀ {k : ℕ}, 2 ≤ k → k ≤ n - 1 →
      (∃ P ⊆ unitCube (Fin n), Convex.IsPolytope P ∧
        iteratedLiftAndProject k P ⊂ heightOp k P) ∧
      (∃ Q ⊆ unitCube (Fin n), Convex.IsPolytope Q ∧
        heightOp k Q ⊂ bccOp k Q)) ∧
    ((6 : ℤ) ∣ ((n : ℤ) - 1) →
      ∃ P ⊆ unitCube (Fin n), Convex.IsPolytope P ∧
        integerHull P = iteratedLiftAndProject 2 P ∧
        iteratedLiftAndProject 2 P ⊂ heightOp ((n - 1) / 6) P) := by
  refine ⟨?_, fun {_} hk₂ hkn ↦ ⟨?_, ?_⟩, exists_polytope_lp_two_strictSubset_heightOp_div_six⟩
  · intro k hk P hP
    exact ⟨iteratedLiftAndProject_subset_heightOp_of_le_card (by simpa using hk) hP,
      heightOp_subset_bccOp k P⟩
  · obtain ⟨P, hP_cube, hP_poly, _, hssub⟩ := exists_polytope_lp_strictSubset_heightOp hk₂ hkn
    exact ⟨P, hP_cube, hP_poly, hssub⟩
  · obtain ⟨Q, hQ_cube, hQ_poly, _, hssub⟩ := exists_polytope_heightOp_strictSubset_bccOp hk₂ hkn
    exact ⟨Q, hQ_cube, hQ_poly, hssub⟩

private lemma rltProd_eq_sum_bh {V : Type*} [DecidableEq V] (g : Finset V → ℝ)
    (U₁ U₂ : Finset V) :
    rltProd g U₁ U₂ = ∑ T ∈ U₂.powerset, (-1 : ℝ) ^ T.card * g (U₁ ∪ T) := rfl

private lemma rowShift_apply_eq_bh {n : Type*} [Fintype n] [DecidableEq n] (a : n → ℝ) (β : ℝ)
    (y : Finset n → ℝ) (S : Finset n) :
    rowShift a β y S = (∑ r : n, a r * y (insert r S)) - β * y S := rfl

private lemma rltProd_deg_one_bh {V : Type*} [DecidableEq V] {g : Finset V → ℝ}
    (hg : ∀ I : Finset V, 2 ≤ I.card → g I = 0) :
    (∀ U₁ U₂ : Finset V, 2 ≤ U₁.card → rltProd g U₁ U₂ = 0) ∧
    (∀ (w : V) (U₂ : Finset V), w ∉ U₂ → rltProd g {w} U₂ = g {w}) ∧
    (∀ U₂ : Finset V, rltProd g ∅ U₂ = g ∅ - ∑ w ∈ U₂, g {w}) := by
  have h2 (U₁ U₂ : Finset V) (hU₁ : 2 ≤ U₁.card) : rltProd g U₁ U₂ = 0 := by
    rw [rltProd_eq_sum_bh]; exact Finset.sum_eq_zero fun T _ ↦ by
      rw [hg _ (hU₁.trans (Finset.card_le_card Finset.subset_union_left)), mul_zero]
  have h1 (w : V) (U₂ : Finset V) (hwU₂ : w ∉ U₂) : rltProd g {w} U₂ = g {w} := by
    rw [rltProd_eq_sum_bh, Finset.sum_eq_single ∅] <;> [simp; skip; simp]
    intro T hT hT0
    have hwT : w ∉ T := Finset.notMem_mono (Finset.mem_powerset.mp hT) hwU₂
    have hT1 : 1 ≤ T.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hT0)
    rw [Finset.singleton_union, hg (insert w T) (by rw [Finset.card_insert_of_notMem hwT]; omega),
      mul_zero]
  refine ⟨h2, h1, fun U₂ ↦ ?_⟩; induction U₂ using Finset.induction_on with
  | empty => simp [rltProd_eq_sum_bh]
  | insert u W huW ih =>
    rw [rltProd_eq_sum_bh, Finset.sum_powerset_insert huW, Finset.sum_insert huW]
    have hr0 : (∑ T ∈ W.powerset, (-1 : ℝ) ^ T.card * g (∅ ∪ T)) = rltProd g ∅ W := rfl
    have hr1 : (∑ T ∈ W.powerset, (-1 : ℝ) ^ (insert u T).card * g (∅ ∪ insert u T)) =
        -rltProd g {u} W := by
      rw [rltProd_eq_sum_bh, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [Finset.card_insert_of_notMem (Finset.notMem_mono (Finset.mem_powerset.mp hT) huW),
        pow_succ, Finset.empty_union, Finset.singleton_union]; ring
    rw [hr0, ih, hr1, h1 u W huW]; ring

private lemma const_mem_sheraliAdams_two_row_slice {n k : ℕ} (hk₂ : 2 ≤ k) (hkn : k ≤ n - 1) :
    (fun _ : Fin n ↦ (1 : ℝ) / (2 * (n : ℝ) - (k : ℝ))) ∈
      sheraliAdams k
        (Matrix.of fun (ℓ : Fin 2) (_ : Fin n) ↦ if ℓ = 0 then (1 : ℝ) else -1)
        (fun ℓ : Fin 2 ↦ if ℓ = 0 then (1 / 2 : ℝ) else -((k : ℝ) - 1 / 2)) := by
  let D : ℝ := 2 * (n : ℝ) - (k : ℝ)
  have hnk : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ n)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk₂
  have hD_pos : 0 < D := by dsimp [D]; linarith
  let α : ℝ := 1 / D; have hα_nn : 0 ≤ α := by positivity
  have hD_mul : D * α = 1 := mul_one_div_cancel hD_pos.ne'
  let y : Finset (Fin n) → ℝ := fun I ↦ if I = ∅ then 1 else if I.card = 1 then α else 0
  have hy_empty : y ∅ = 1 := by simp [y]
  have hy_sing (w : Fin n) : y {w} = α := by simp [y]
  have hy_ge2 (I : Finset (Fin n)) (hI : 2 ≤ I.card) : y I = 0 := by
    dsimp [y]; rw [ite_eq_right_iff.mpr (by rintro rfl; simp at hI),
      ite_eq_right_iff.mpr (by omega)]
  obtain ⟨hy_r2, hy_r1, hy_r0⟩ := rltProd_deg_one_bh hy_ge2
  refine ⟨y, ⟨hy_empty, fun U₁ U₂ hd hc ↦ ?_, fun ℓ U₁ U₂ hd hc ↦ ?_⟩, fun w ↦ (hy_sing w).symm⟩
  · rcases lt_or_ge U₁.card 2 with hlt | hge
    · interval_cases hU₁c : U₁.card
      · obtain rfl := Finset.card_eq_zero.mp hU₁c; rw [hy_r0 U₂, hy_empty]
        have hsum_eq : ∑ w ∈ U₂, y {w} = (U₂.card : ℝ) * α := by simp [hy_sing]
        have hcard_le : (U₂.card : ℝ) ≤ (k : ℝ) + 1 :=
          by exact_mod_cast (by simpa using hc : U₂.card ≤ k + 1)
        have hbox : ((k : ℝ) + 1) * α ≤ 1 := by
          rw [show ((k : ℝ) + 1) * α = ((k : ℝ) + 1) / D by dsimp [α]; ring, div_le_one hD_pos]
          dsimp [D]; linarith
        linarith [mul_le_mul_of_nonneg_right hcard_le hα_nn]
      · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hU₁c
        rw [hy_r1 w U₂ (Finset.disjoint_left.mp hd (Finset.mem_singleton_self w)), hy_sing]
        exact hα_nn
    · exact (hy_r2 U₁ U₂ hge).ge
  · let cℓ : ℝ := if ℓ = 0 then (1 : ℝ) else -1
    let βℓ : ℝ := if ℓ = 0 then (1 / 2 : ℝ) else -((k : ℝ) - 1 / 2)
    let g := rowShift (fun _ : Fin n ↦ cℓ) βℓ y
    have hg_ge2 (I : Finset (Fin n)) (hI : 2 ≤ I.card) : g I = 0 := by
      simp only [g, rowShift_apply_eq_bh, hy_ge2 I hI, mul_zero, sub_zero]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [hy_ge2 _ (hI.trans (Finset.card_le_card (Finset.subset_insert j I))), mul_zero]
    have hg_sing (w : Fin n) : g {w} = (cℓ - βℓ) * α := by
      simp only [g, rowShift_apply_eq_bh, hy_sing]
      have hsum : ∑ j : Fin n, cℓ * y (insert j {w}) = cℓ * α := by
        rw [Finset.sum_eq_single w]
        · rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self w), hy_sing]
        · intro j _ hjw; rw [hy_ge2 _ (by rw [Finset.card_pair hjw]), mul_zero]
        · simp
      rw [hsum]; ring
    have hg_empty : g ∅ = (n : ℝ) * cℓ * α - βℓ := by
      simp only [g, rowShift_apply_eq_bh, Finset.insert_empty, hy_sing, hy_empty,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    obtain ⟨hg_r2, hg_r1, hg_r0⟩ := rltProd_deg_one_bh hg_ge2
    change 0 ≤ rltProd g U₁ U₂
    have hβ_le : βℓ ≤ cℓ := by fin_cases ℓ <;> simp [cℓ, βℓ] <;> linarith
    have hdiff_nn : 0 ≤ (cℓ - βℓ) * α := mul_nonneg (sub_nonneg.mpr hβ_le) hα_nn
    have hrow : (k : ℝ) * ((cℓ - βℓ) * α) ≤ (n : ℝ) * cℓ * α - βℓ := by
      fin_cases ℓ
      · simp only [Fin.zero_eta, Fin.isValue, cℓ, βℓ, ↓reduceIte]
        have hid : (n : ℝ) * 1 * α - 1 / 2 - (k : ℝ) * ((1 - 1 / 2) * α) =
            (D * α - 1) / 2 := by dsimp [D]; ring
        linarith [hD_mul]
      · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, cℓ, βℓ, ↓reduceIte]
        have hid : D * (((n : ℝ) * (-1) * α - -((k : ℝ) - 1 / 2)) -
            (k : ℝ) * ((-1 - -((k : ℝ) - 1 / 2)) * α)) =
            2 * ((k : ℝ) - 1) * ((n : ℝ) - (k : ℝ)) := by
          calc D * (((n : ℝ) * (-1) * α - -((k : ℝ) - 1 / 2)) -
                  (k : ℝ) * ((-1 - -((k : ℝ) - 1 / 2)) * α))
              = (D * α) * (-(n : ℝ) - (k : ℝ) * ((k : ℝ) - 3 / 2)) +
                  ((k : ℝ) - 1 / 2) * D := by ring
            _ = 2 * ((k : ℝ) - 1) * ((n : ℝ) - (k : ℝ)) := by rw [hD_mul]; dsimp [D]; ring
        have hprod_nn : 0 ≤ 2 * ((k : ℝ) - 1) * ((n : ℝ) - (k : ℝ)) := by nlinarith
        nlinarith
    rcases lt_or_ge U₁.card 2 with hlt | hge
    · interval_cases hU₁c : U₁.card
      · obtain rfl := Finset.card_eq_zero.mp hU₁c; rw [hg_r0 U₂, hg_empty]
        have hsum_eq : ∑ w ∈ U₂, g {w} = (U₂.card : ℝ) * ((cℓ - βℓ) * α) := by simp [hg_sing]
        have hcard_le : (U₂.card : ℝ) ≤ (k : ℝ) :=
          by exact_mod_cast (by simpa using hc : U₂.card ≤ k)
        linarith [mul_le_mul_of_nonneg_right hcard_le hdiff_nn]
      · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hU₁c
        rw [hg_r1 w U₂ (Finset.disjoint_left.mp hd (Finset.mem_singleton_self w)), hg_sing]
        exact hdiff_nn
    · exact (hg_r2 U₁ U₂ hge).ge

/-- **Incomparability of $T^k$ and $\mathcal{T}^{\pi, k}$ (direction $\mathcal{T}^{\pi, k}(P)
\subsetneq T^k(P)$ for $2 \le k \le n - 1$)**: for every `2 ≤ k ≤ n - 1` and every ordering
`π : Fin n ≃ Fin n`, there exists a convex polytope `P ⊆ unitCube (Fin n)` such that
`(skewedKTree π k).hull P ⊂ heightOp k P`. -/
theorem exists_polytope_skewedKTree_strictSubset_heightOp {n k : ℕ} (hk₂ : 2 ≤ k)
    (hkn : k ≤ n - 1) (π : Fin n ≃ Fin n) :
    ∃ P : Set (Fin n → ℝ), P ⊆ unitCube (Fin n) ∧ Convex.IsPolytope P ∧
      (skewedKTree π k).hull P ⊂ heightOp k P := by
  let A : Matrix (Fin 2) (Fin n) ℝ := Matrix.of fun ℓ _ ↦ if ℓ = 0 then (1 : ℝ) else -1
  let β : Fin 2 → ℝ := fun ℓ ↦ if ℓ = 0 then (1 / 2 : ℝ) else -((k : ℝ) - 1 / 2)
  let P : Set (Fin n → ℝ) := cubePolytope A β
  have hsum_le : ∀ x ∈ P, ∑ i : Fin n, x i ≤ (k : ℝ) - 1 / 2 := fun x ⟨_, hAx⟩ ↦ by
    have h1 := hAx 1
    simp only [A, β, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.isValue, one_ne_zero,
      ↓reduceIte, neg_one_mul, Finset.sum_neg_distrib] at h1; linarith
  have hskew : (skewedKTree π k).hull P = integerHull P :=
    skewedKTree_hull_eq_integerHull_of_sum_le π (by norm_num : (0 : ℝ) < 1 / 2)
      (cubePolytope_subset_unitCube A β) hsum_le
  refine ⟨P, cubePolytope_subset_unitCube A β, isPolytope_cubePolytope A β, ?_⟩
  rw [hskew]; refine lt_iff_le_not_ge.mpr
    ⟨integerHull_subset_heightOp k (cubePolytope_subset_unitCube A β), fun hsub ↦ ?_⟩
  let D : ℝ := 2 * (n : ℝ) - (k : ℝ)
  have hnk : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ n)
  have hD_pos : 0 < D := by dsimp [D]; linarith
  let x_SA : Fin n → ℝ := fun _ ↦ (1 : ℝ) / D
  have hx_int : x_SA ∈ integerHull P :=
    hsub (sheraliAdams_subset_heightOp k A β (const_mem_sheraliAdams_two_row_slice hk₂ hkn))
  rw [integerHull_eq_convexHull_inter_zeroOnePoints (cubePolytope_subset_unitCube A β)] at hx_int
  let f : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i : Fin n, LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
  have hsub_ge1 : P ∩ zeroOnePoints (Fin n) ⊆ f ⁻¹' Set.Ici 1 := by
    rintro z ⟨⟨hz_cube, hAz⟩, hz01⟩; have hz0 := hAz 0
    simp only [A, β, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.isValue, ↓reduceIte,
      one_mul] at hz0
    have hex1 : ∃ i : Fin n, z i = 1 := by
      by_contra hall; push Not at hall
      linarith [Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦ (hz01 i).resolve_right (hall i)]
    obtain ⟨i₀, hi₀⟩ := hex1
    simpa [f] using (hi₀ ▸ Finset.single_le_sum (fun i _ ↦ (mem_unitCube_iff.mp hz_cube i).1)
      (Finset.mem_univ i₀) : (1 : ℝ) ≤ ∑ i : Fin n, z i)
  have hge1_xSA : 1 ≤ ∑ i : Fin n, x_SA i := by
    simpa [f] using convexHull_min hsub_ge1 ((convex_Ici 1).linear_preimage f) hx_int
  have hlt1_xSA : ∑ i : Fin n, x_SA i < 1 := by
    simp only [x_SA, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div]
    rw [div_lt_one hD_pos]; dsimp [D]; linarith
  linarith

/-- **Incomparability of $T^1$ and $\mathcal{T}^{\pi, 1}$ for $n \ge 4$**: on the empty graph
`⊥` over `Fin n` (`4 ≤ n`), the fractional clique polytope `P = fractionalCliquePolytope ⊥`
satisfies `(skewedKTree π 1).hull P = integerHull P ⊂ heightOp 1 P` for every ordering `π`. -/
theorem exists_polytope_skewedKTree_one_strictSubset_heightOp {n : ℕ} (hn : 4 ≤ n)
    (π : Fin n ≃ Fin n) :
    ∃ P : Set (Fin n → ℝ), P ⊆ unitCube (Fin n) ∧ Convex.IsPolytope P ∧
      (skewedKTree π 1).hull P ⊂ heightOp 1 P := by
  let G : SimpleGraph (Fin n) := ⊥
  let P : Set (Fin n → ℝ) := fractionalCliquePolytope G
  have hP_eq : P = cubePolytope (graphStableSetMatrix (⊤ : SimpleGraph (Fin n)))
      (graphStableSetRhs (⊤ : SimpleGraph (Fin n))) := by
    rw [cubePolytope_graphStableSetMatrix, ← compl_bot]; rfl
  have hcl_le : G.cliqueNum ≤ 1 := by
    obtain ⟨s, hs_cl, hs_card⟩ := G.exists_isNClique_cliqueNum
    rw [← hs_card]; exact Finset.card_le_one.mpr fun u hu v hv ↦ by
      by_contra hne; exact hs_cl hu hv hne
  have hskew : (skewedKTree π 1).hull P = integerHull P :=
    Set.Subset.antisymm ((skewedKTree_hull_antitone π hcl_le P).trans_eq
        (skewedKTree_hull_fractionalCliquePolytope π G))
      ((skewedKTree π 1).integerHull_subset_hull (hP_eq ▸ cubePolytope_subset_unitCube _ _))
  refine ⟨P, hP_eq ▸ cubePolytope_subset_unitCube _ _, hP_eq ▸ isPolytope_cubePolytope _ _, ?_⟩
  rw [hskew]; refine lt_iff_le_not_ge.mpr
    ⟨integerHull_subset_heightOp 1 (hP_eq ▸ cubePolytope_subset_unitCube _ _), fun hsub ↦ ?_⟩
  let x₃ : Fin n → ℝ := fun _ ↦ (1 : ℝ) / ((1 : ℕ) + 2)
  have hx₃_height : x₃ ∈ heightOp 1 P := by
    rw [hP_eq]
    exact sheraliAdams_subset_heightOp 1 _ _ (const_div_mem_sheraliAdams_completeGraph 1)
  have hx₃_int : x₃ ∈ integerHull (edgeStableSetPolytope (⊤ : SimpleGraph (Fin n))) := by
    have hmem := hsub hx₃_height; dsimp only [P, G] at hmem
    rwa [fractionalCliquePolytope_def, compl_bot] at hmem
  have hle1 := integerHull_edgeStableSetPolytope_top_sum_le_one hx₃_int
  have hgt1 : 1 < ∑ v : Fin n, x₃ v := by
    simp only [x₃, Nat.cast_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  linarith

private lemma mem_hull_skewedKTreeAux_of_prefix_ones {α : Type*} {k : ℕ} :
    ∀ (ord₁ ord₂ : List α) (ones : ℕ), ones + ord₁.length = k →
      ∀ {P : Set (α → ℝ)} {x : α → ℝ}, x ∈ P → (∀ a ∈ ord₁, x a = 1) →
        x ∈ (skewedKTreeAux k (ord₁ ++ ord₂) ones).hull P
  | [], ord₂, ones, hlen, P, x, hxP, _ => by
    have hones : ones = k := by simpa using hlen
    subst hones
    cases ord₂ with
    | nil =>
      rw [List.nil_append, skewedKTreeAux_def]; dsimp only
      rw [BBTree.hull_leaf]; exact subset_convexHull ℝ P hxP
    | cons j tl =>
      rw [List.nil_append, skewedKTreeAux_def]; dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ (lt_irrefl ones h).elim), BBTree.hull_leaf]
      exact subset_convexHull ℝ P hxP
  | i :: rest, ord₂, ones, hlen, P, x, hxP, hones_val => by
    have hlt : ones < k := by simp only [List.length_cons] at hlen; omega
    rw [List.cons_append, skewedKTreeAux_def]; dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim), BBTree.hull_branch]
    refine subset_convexHull ℝ _ (Or.inr ?_)
    exact mem_hull_skewedKTreeAux_of_prefix_ones (k := k) rest ord₂ (ones + 1)
      (by simp only [List.length_cons] at hlen; omega) (P := P ∩ {y | y i = 1})
      ⟨hxP, hones_val i List.mem_cons_self⟩ fun a ha ↦ hones_val a (List.mem_cons_of_mem i ha)

/-- **Incomparability of $T^k$ and $\mathcal{T}^{\pi, k}$ (direction $T^k(P) \subsetneq
\mathcal{T}^{\pi, k}(P)$)**: for every `1 ≤ k < n` and every ordering `π : Fin n ≃ Fin n`, the
singleton polytope `P = {fun j ↦ if (π.symm j).1 < k then 1 else 1 / 2}` satisfies
`heightOp k P = ∅`, `(skewedKTree π k).hull P = P`, and `heightOp k P ⊂ (skewedKTree π k).hull P`.
-/
theorem exists_polytope_heightOp_strictSubset_skewedKTree {n k : ℕ} (hk₁ : 1 ≤ k) (hkn : k < n)
    (π : Fin n ≃ Fin n) :
    ∃ P : Set (Fin n → ℝ), P ⊆ unitCube (Fin n) ∧ Convex.IsPolytope P ∧
      heightOp k P = ∅ ∧ (skewedKTree π k).hull P = P ∧
      heightOp k P ⊂ (skewedKTree π k).hull P := by
  let x₀ : Fin n → ℝ := fun j ↦ if (π.symm j).1 < k then 1 else 1 / 2
  let P : Set (Fin n → ℝ) := {x₀}
  have hP_cube : P ⊆ unitCube (Fin n) := by
    rintro _ rfl; rw [mem_unitCube_iff]; intro j; dsimp [x₀]; split_ifs <;> norm_num
  have hP_poly : Convex.IsPolytope P := Convex.isPolytope_iff.mpr ⟨{x₀}, by simp [P]⟩
  have hheight_empty : heightOp k P = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
    let j_last : Fin n := π ⟨k, hkn⟩
    have hx₀_half : x₀ j_last = 1 / 2 := by simp [x₀, j_last]
    have hy_T := mem_heightOp_iff.mp hy (.branch j_last .leaf .leaf) (by simp [hk₁])
    have h0 : P ∩ {x | x j_last = 0} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzP, hz0⟩ ↦ by
      rw [Set.mem_singleton_iff.mp hzP] at hz0; change x₀ j_last = 0 at hz0; linarith
    have h1 : P ∩ {x | x j_last = 1} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzP, hz1⟩ ↦ by
      rw [Set.mem_singleton_iff.mp hzP] at hz1; change x₀ j_last = 1 at hz1; linarith
    simp [BBTree.hull_branch, h0, h1] at hy_T
  have hskew_eq : (skewedKTree π k).hull P = P := by
    refine Set.Subset.antisymm ((skewedKTree π k).hull_subset (convex_singleton x₀)) ?_
    rintro _ rfl; rw [skewedKTree_def]
    have hsplit : (List.finRange n).map π =
        ((List.finRange n).take k).map π ++ ((List.finRange n).drop k).map π := by
      rw [← List.map_append, List.take_append_drop]
    rw [hsplit]
    refine mem_hull_skewedKTreeAux_of_prefix_ones (((List.finRange n).take k).map π)
      (((List.finRange n).drop k).map π) 0 ?_ (Set.mem_singleton x₀) ?_
    · simp [List.length_take, List.length_finRange, Nat.min_eq_left hkn.le]
    · intro a ha; obtain ⟨i, hi_take, rfl⟩ := List.mem_map.mp ha
      obtain ⟨idx, hidx_lt, hi_eq⟩ := List.mem_take_iff_getElem.mp hi_take
      have hi_val : i.1 < k := by
        rw [← hi_eq, List.getElem_finRange]
        exact lt_of_lt_of_le hidx_lt (Nat.min_le_left k _)
      simp [x₀, hi_val]
  refine ⟨P, hP_cube, hP_poly, hheight_empty, hskew_eq, ?_⟩
  rw [hheight_empty, hskew_eq]; exact Set.empty_ssubset.mpr ⟨x₀, rfl⟩

/-- **Boundary erratum witness for unpermuted coordinate indexing in `skewedKTree`**: on
`n = 2, k = 1` with `P_id = {fun j : Fin 2 ↦ if j.1 < 1 then 1 else 1 / 2}` and
`π = Equiv.swap 0 1`, both `(skewedKTree π 1).hull P_id` and `heightOp 1 P_id` are empty, showing
that the singleton separation requires indexing the `k` ones along `π`. -/
theorem remark5_unpermuted_singleton_eq_empty_of_swap :
    let P_id : Set (Fin 2 → ℝ) := {fun j : Fin 2 ↦ if j.1 < 1 then (1 : ℝ) else 1 / 2}
    let π : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    (skewedKTree π 1).hull P_id = ∅ ∧ heightOp 1 P_id = ∅ := by
  intro P_id π
  have h0 : P_id ∩ {x : Fin 2 → ℝ | x 1 = 0} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzP, hz0⟩ ↦ by
      rw [Set.mem_singleton_iff.mp hzP] at hz0
      change (if (1 : ℕ) < 1 then (1 : ℝ) else 1 / 2) = 0 at hz0; norm_num at hz0
  have h1 : P_id ∩ {x : Fin 2 → ℝ | x 1 = 1} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzP, hz1⟩ ↦ by
      rw [Set.mem_singleton_iff.mp hzP] at hz1
      change (if (1 : ℕ) < 1 then (1 : ℝ) else 1 / 2) = 1 at hz1; norm_num at hz1
  refine ⟨?_, Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_⟩
  · have hlist : (List.finRange 2).map π = [1, 0] := by decide
    rw [skewedKTree_def, hlist, skewedKTreeAux_def]; simp [BBTree.hull_branch, h0, h1]
  · have hy_T := mem_heightOp_iff.mp hy (.branch 1 .leaf .leaf) (by simp)
    simp [BBTree.hull_branch, h0, h1] at hy_T

end Papers.arxiv_2311_00185
