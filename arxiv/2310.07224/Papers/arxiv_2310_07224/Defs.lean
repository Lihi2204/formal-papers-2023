module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Roth, Ying Cui, "On $O(n)$ Algorithms
   for Projection onto the Top-$k$-sum Sublevel Set", arXiv:2310.07224 (v1),
   https://arxiv.org/abs/2310.07224, DOI: https://doi.org/10.1007/s12532-024-00273-9. Original
   paper Copyright (c) 2024 Jake Roth, Ying Cui, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Optimization.GameTheory.VariationalInequality

/-!
# Top-$k$-Sum Operator, Sublevel Ball, Order Structure, and Euclidean Projection

Foundational objects, variational identities, order-structure partitions, and closed-form edge cases
for Euclidean projection onto the top-$k$-sum constraint from Jake Roth and Ying Cui, *On $O(n)$
Algorithms for Projection onto the Top-$k$-sum Constraint* (`arXiv:2310.07224v1`):

1. **Ambient vectors, coordinate permutations, and nonincreasing rearrangement**: indicator vectors
   `onesVec` and `topOnesVec`, isometric coordinate action `permVec`, and nonincreasing
   rearrangement `sortedVec` on `EuclideanSpace ℝ (Fin n)`.
2. **Top-$k$-sum operator and capped-simplex / Rockafellar–Uryasev duality**: `topKSum`, subset-sum
   and capped-simplex (`phiSet`) characterizations, sublinearity, convexity, continuity, and the
   discrete uniform superquantile variational formula.
3. **Top-$k$-sum sublevel ball and metric projection**: `topKSumBall` and `projTopKSumBall` built on
   `GameTheory.hilbertProjection`, variational inequality characterization, permutation
   equivariance, and shift reduction to zero budget.
4. **Order-structure breakpoints and three-block partition**: index blocks `alphaIdx`, `betaIdx`,
   `gammaIdx`, the $k$-th largest entry `kthSortedVal`, tie breakpoints `breakK0` and `breakK1`, and
   uniqueness of the order-structure triple.
5. **Boundary tightness and closed-form edge cases**: boundary equality when `r < topKSum k x₀`,
   closed forms for `k = 1` and `k = n`, and a `Fin 2` counterexample recording the reversed-sign
   discrepancy in the full-sum formula of Section 2.

## Main declarations

- `onesVec`, `topOnesVec`, `permVec`, `sortedVec`.
- `topKSum`, `phiSet`, `inner_le_topKSum_of_mem_phiSet`, `exists_mem_phiSet_inner_eq_topKSum`,
  `convexOn_topKSum`, `continuous_topKSum`, `topKSum_le_mul_add_sum_max`,
  `topKSum_eq_mul_kthSortedVal_add_sum_max`, `div_topKSum_eq_sInf`.
- `topKSumBall`, `projTopKSumBall`, `eq_projTopKSumBall_iff`, `projTopKSumBall_permVec`,
  `projTopKSumBall_add_smul_onesVec`, `projTopKSumBall_eq_shift_zero`.
- `alphaIdx`, `betaIdx`, `gammaIdx`, `kthSortedVal`, `breakK0`, `breakK1`, `lt_breakK0_iff`,
  `mem_beta_break_iff`, `breakK1_le_iff`, `eq_breakK0_and_eq_breakK1_of_order_structure`.
- `topKSum_projTopKSumBall_eq_of_lt`, `projTopKSumBall_one`, `projTopKSumBall_full_of_lt`,
  `exists_infeasible_fullSum_reversed_sign_not_mem`.

## Source correspondence

Read against `topksum.tex` (`arXiv:2310.07224v1`):

- Section 1 (`\label{eq:maxksum_projection}`, discrete uniform superquantile discussion):
  `sortedVec`, `topKSum`, `topKSumBall`, `projTopKSumBall`, `topKSum_le_mul_add_sum_max`,
  `topKSum_eq_mul_kthSortedVal_add_sum_max`, `div_topKSum_eq_sInf`.
- Section 1, Notation and preliminaries:
  `onesVec`, `topOnesVec`, `permVec`, `alphaIdx`, `betaIdx`, `gammaIdx`, `kthSortedVal`,
  `breakK0`, `breakK1`, `eq_breakK0_and_eq_breakK1_of_order_structure`.
- Section 2 (`\label{sec:background}`, opening remarks and `\label{eq:maxksum_projection_RU}`) and
  Section 3.2: `phiSet`, `topKSum_projTopKSumBall_eq_of_lt`,
  `projTopKSumBall_one`, `projTopKSumBall_full_of_lt`,
  `exists_infeasible_fullSum_reversed_sign_not_mem`.

## Formalization Notes

- Statement discrepancy in Section 2 (`topksum.tex`, line 446): for
  an infeasible input $x^0 \in \mathbb{R}^n$ ($T_{(n)}(x^0) > r$) in the full-sum case $k = n$, the
  prose writes $\tilde{x}_i = x^0_i - (r - \mathbf{1}_n^\top x^0) / n$, whose numerator sign shifts
  $x^0$ away from the half-space $\mathbf{1}_n^\top x \leq r$. The Euclidean projection onto
  $\mathcal{B}^r_{(n)}$ has the negated shift $\tilde{x}_i = x^0_i - (\mathbf{1}_n^\top x^0 - r)/n$,
  formalized in `projTopKSumBall_full_of_lt`, while
  `exists_infeasible_fullSum_reversed_sign_not_mem` records a concrete `Fin 2` witness showing that
  the literal formula with $(r - \mathbf{1}_n^\top x^0) / n$ exits the feasible set.
-/

@[expose] public section

namespace Papers.arxiv_2310_07224

open Finset

/-! ### 1. Ambient Euclidean vectors, permutations, and nonincreasing rearrangement -/

section IndicatorVectors

/-- The all-ones vector in `EuclideanSpace ℝ (Fin n)`. -/
def onesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
theorem onesVec_def (n : ℕ) : onesVec n = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := rfl
@[simp, grind =] theorem onesVec_ofLp_apply (n : ℕ) (i : Fin n) : (onesVec n).ofLp i = 1 := rfl

/-- Squared Euclidean norm of `onesVec n`. -/
theorem norm_sq_onesVec (n : ℕ) : ‖onesVec n‖ ^ 2 = (n : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp

/-- Indicator vector in `EuclideanSpace ℝ (Fin n)` of the first `k` coordinates `{i | i.1 < k}`. -/
def topOnesVec (n k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ if i.1 < k then (1 : ℝ) else 0)
theorem topOnesVec_def (n k : ℕ) :
    topOnesVec n k = WithLp.toLp 2 (fun i : Fin n ↦ if i.1 < k then (1 : ℝ) else 0) := rfl
@[simp, grind =] theorem topOnesVec_ofLp_apply (n k : ℕ) (i : Fin n) :
    (topOnesVec n k).ofLp i = if i.1 < k then 1 else 0 := rfl

end IndicatorVectors

section PermAndSort

variable {n : ℕ}

/-- Inner product with `onesVec` on the left sums the coordinates of `x`. -/
theorem inner_onesVec_left (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (onesVec n) x = ∑ i : Fin n, x.ofLp i := by simp [PiLp.inner_apply]

/-- Inner product with `onesVec` on the right sums the coordinates of `x`. -/
theorem inner_onesVec_right (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (onesVec n) = ∑ i : Fin n, x.ofLp i := by rw [real_inner_comm, inner_onesVec_left]

/-- Inner product with `topOnesVec n k` on the left sums coordinates below `k`. -/
theorem inner_topOnesVec_left (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (topOnesVec n k) x = ∑ i : Fin n, if i.1 < k then x.ofLp i else 0 := by
  simp [PiLp.inner_apply]

/-- Coordinate permutation of `x : EuclideanSpace ℝ (Fin n)` by `π : Equiv.Perm (Fin n)`, with
`i`-th entry `x.ofLp (π i)`. -/
def permVec (π : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (x.ofLp ∘ π)
theorem permVec_def (π : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    permVec π x = WithLp.toLp 2 (x.ofLp ∘ π) := rfl
@[simp, grind =] theorem permVec_ofLp_apply (π : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : (permVec π x).ofLp i = x.ofLp (π i) := rfl
@[simp, grind =] theorem permVec_refl (x : EuclideanSpace ℝ (Fin n)) :
    permVec (Equiv.refl (Fin n)) x = x := by ext i; rfl
@[simp, grind =] theorem permVec_symm_permVec (π : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : permVec π.symm (permVec π x) = x := by ext i; simp
@[simp, grind =] theorem permVec_permVec_symm (π : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : permVec π (permVec π.symm x) = x := by ext i; simp

/-- Composition law for coordinate permutations on `EuclideanSpace ℝ (Fin n)`. -/
theorem permVec_permVec (π σ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    permVec π (permVec σ x) = permVec (σ * π) x := by ext i; simp [Equiv.Perm.mul_apply]

/-- Coordinate permutation distributes over vector addition. -/
theorem permVec_add (π : Equiv.Perm (Fin n)) (x y : EuclideanSpace ℝ (Fin n)) :
    permVec π (x + y) = permVec π x + permVec π y := by ext i; rfl

/-- Coordinate permutation distributes over vector subtraction. -/
theorem permVec_sub (π : Equiv.Perm (Fin n)) (x y : EuclideanSpace ℝ (Fin n)) :
    permVec π (x - y) = permVec π x - permVec π y := by ext i; rfl

/-- Coordinate permutation commutes with scalar multiplication. -/
theorem permVec_smul (π : Equiv.Perm (Fin n)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    permVec π (c • x) = c • permVec π x := by ext i; rfl

@[simp, grind =] theorem permVec_zero (π : Equiv.Perm (Fin n)) :
    permVec π (0 : EuclideanSpace ℝ (Fin n)) = 0 := by ext i; rfl
@[simp, grind =] theorem permVec_onesVec (π : Equiv.Perm (Fin n)) :
    permVec π (onesVec n) = onesVec n := by ext i; rfl
/-- Coordinate permutation preserves the sum of all coordinates. -/
theorem sum_permVec (π : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, (permVec π x).ofLp i = ∑ i : Fin n, x.ofLp i :=
  Equiv.sum_comp π x.ofLp

/-- Coordinate permutation preserves the Euclidean inner product. -/
@[simp] theorem inner_permVec (π : Equiv.Perm (Fin n)) (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (permVec π x) (permVec π y) = inner ℝ x y := by
  simp only [PiLp.inner_apply, permVec_ofLp_apply]
  exact Equiv.sum_comp π fun i ↦ inner ℝ (x.ofLp i) (y.ofLp i)

/-- Coordinate permutation preserves the Euclidean norm. -/
@[simp] theorem norm_permVec (π : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖permVec π x‖ = ‖x‖ := by
  have hsq : ‖permVec π x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_permVec]
  nlinarith [norm_nonneg (permVec π x), norm_nonneg x]

/-- Coordinate permutation is an isometry on `EuclideanSpace ℝ (Fin n)`. -/
@[simp] theorem dist_permVec (π : Equiv.Perm (Fin n)) (x y : EuclideanSpace ℝ (Fin n)) :
    dist (permVec π x) (permVec π y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← permVec_sub, norm_permVec]

/-- Nonincreasing rearrangement of `x : EuclideanSpace ℝ (Fin n)`, obtained by applying
`TauCeti.decSort` to its underlying tuple. -/
noncomputable def sortedVec (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (TauCeti.decSort x.ofLp)
theorem sortedVec_def (x : EuclideanSpace ℝ (Fin n)) :
    sortedVec x = WithLp.toLp 2 (TauCeti.decSort x.ofLp) := rfl
@[simp, grind =] theorem sortedVec_ofLp (x : EuclideanSpace ℝ (Fin n)) :
    (sortedVec x).ofLp = TauCeti.decSort x.ofLp := rfl

/-- `sortedVec x` arises from `x` via the canonical descending-sort permutation
`Tuple.sortDesc x.ofLp`. -/
theorem sortedVec_eq_permVec_sortDesc (x : EuclideanSpace ℝ (Fin n)) :
    sortedVec x = permVec (Tuple.sortDesc x.ofLp) x :=
  WithLp.ofLp_injective 2 (TauCeti.decSort_eq_comp_sortDesc x.ofLp)

/-- The coordinates of `sortedVec x` are ordered nonincreasingly (`Antitone`). -/
theorem antitone_sortedVec (x : EuclideanSpace ℝ (Fin n)) : Antitone (sortedVec x).ofLp :=
  TauCeti.decSort_antitone x.ofLp

@[simp, grind =] theorem sortedVec_permVec (π : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    sortedVec (permVec π x) = sortedVec x :=
  WithLp.ofLp_injective 2 (TauCeti.decSort_comp_perm x.ofLp π)

/-- Any vector whose coordinates are already nonincreasing is fixed by `sortedVec`. -/
theorem sortedVec_eq_self_of_antitone {x : EuclideanSpace ℝ (Fin n)} (hx : Antitone x.ofLp) :
    sortedVec x = x :=
  WithLp.ofLp_injective 2 (TauCeti.decSort_eq_self_of_antitone hx)

@[simp, grind =] theorem sortedVec_sortedVec (x : EuclideanSpace ℝ (Fin n)) :
    sortedVec (sortedVec x) = sortedVec x :=
  sortedVec_eq_self_of_antitone (antitone_sortedVec x)
@[simp] theorem norm_sortedVec (x : EuclideanSpace ℝ (Fin n)) : ‖sortedVec x‖ = ‖x‖ := by
  rw [sortedVec_eq_permVec_sortDesc, norm_permVec]
/-- Nonincreasing rearrangement preserves the sum of all coordinates. -/
theorem sum_sortedVec (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, (sortedVec x).ofLp i = ∑ i : Fin n, x.ofLp i :=
  TauCeti.sum_decSort x.ofLp

/-- Shifting every coordinate by `c` commutes with nonincreasing rearrangement. -/
theorem sortedVec_add_smul_onesVec (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    sortedVec (x + c • onesVec n) = sortedVec x + c • onesVec n := by
  apply WithLp.ofLp_injective 2
  have hcomp : (x + c • onesVec n).ofLp = (fun t : ℝ ↦ t + c) ∘ x.ofLp := by ext i; simp
  rw [sortedVec_ofLp, hcomp,
    TauCeti.decSort_comp_monotone (f := fun t : ℝ ↦ t + c) (fun _ _ hab ↦ by linarith)]
  ext i; simp

/-- Nonnegative scalar multiplication commutes with nonincreasing rearrangement. -/
theorem sortedVec_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (x : EuclideanSpace ℝ (Fin n)) :
    sortedVec (c • x) = c • sortedVec x :=
  WithLp.ofLp_injective 2 (TauCeti.decSort_const_mul hc x.ofLp)

end PermAndSort

/-! ### 2. Top-$k$-sum operator, capped simplex, and Rockafellar–Uryasev formula -/

section TopKSum

private lemma card_filter_lt {n k : ℕ} (hkn : k ≤ n) :
    (univ.filter fun i : Fin n ↦ i.1 < k).card = k := by
  have hmap : (univ.filter fun i : Fin n ↦ i.1 < k) = univ.map (Fin.castLEEmb hkn) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hmap, card_map, card_fin]

/-- The capped simplex `{w ∈ ℝ^n | 0 ≤ w ≤ 1 ∧ ∑ i, w_i = k}` dual to the top-$k$-sum operator. -/
def phiSet (n k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w | (∀ i : Fin n, 0 ≤ w.ofLp i ∧ w.ofLp i ≤ 1) ∧ ∑ i : Fin n, w.ofLp i = (k : ℝ)}
theorem phiSet_def (n k : ℕ) :
    phiSet n k =
      {w | (∀ i : Fin n, 0 ≤ w.ofLp i ∧ w.ofLp i ≤ 1) ∧ ∑ i : Fin n, w.ofLp i = (k : ℝ)} := rfl
@[simp, grind =] theorem mem_phiSet_iff {n k : ℕ} {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ phiSet n k ↔
      (∀ i : Fin n, 0 ≤ w.ofLp i ∧ w.ofLp i ≤ 1) ∧ ∑ i : Fin n, w.ofLp i = (k : ℝ) := Iff.rfl

section TopKSumOps

variable {n : ℕ}

/-- The top-$k$-sum functional on `EuclideanSpace ℝ (Fin n)`, defined as the prefix sum of length
`k` of the nonincreasing rearrangement of `x`. -/
noncomputable def topKSum (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  TauCeti.prefixSum k (TauCeti.decSort x.ofLp)
theorem topKSum_def (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    topKSum k x = TauCeti.prefixSum k (TauCeti.decSort x.ofLp) := rfl

/-- Representation of `topKSum k x` as an indicator sum over `sortedVec x`. -/
theorem topKSum_eq_sum_lt (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    topKSum k x = ∑ i : Fin n, if i.1 < k then (sortedVec x).ofLp i else 0 := by
  rw [topKSum_def, TauCeti.prefixSum_def, sum_filter, sortedVec_ofLp]

/-- Representation of `topKSum k x` as the Euclidean inner product of `topOnesVec n k` with
`sortedVec x`. -/
theorem topKSum_eq_inner_topOnesVec (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    topKSum k x = inner ℝ (topOnesVec n k) (sortedVec x) := by
  rw [topKSum_eq_sum_lt, inner_topOnesVec_left]

@[simp, grind =] theorem topKSum_zero (x : EuclideanSpace ℝ (Fin n)) : topKSum 0 x = 0 :=
  TauCeti.prefixSum_zero _

@[simp, grind =] theorem topKSum_zero_right (k : ℕ) :
    topKSum k (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  rw [topKSum_eq_sum_lt, sortedVec_eq_self_of_antitone fun _ _ _ ↦ le_rfl]; simp

/-- Coordinatewise monotonicity of `topKSum k`. -/
theorem topKSum_mono (k : ℕ) {x y : EuclideanSpace ℝ (Fin n)} (hxy : ∀ i, x.ofLp i ≤ y.ofLp i) :
    topKSum k x ≤ topKSum k y :=
  TauCeti.prefixSum_mono k (TauCeti.decSort_mono hxy)

/-- On a vector whose coordinates are already nonincreasing, `topKSum k x` sums the first `k`
entries directly without sorting. -/
theorem topKSum_of_antitone {x : EuclideanSpace ℝ (Fin n)} (hx : Antitone x.ofLp) (k : ℕ) :
    topKSum k x = ∑ i : Fin n, if i.1 < k then x.ofLp i else 0 := by
  rw [topKSum_eq_sum_lt, sortedVec_eq_self_of_antitone hx]

/-- When `n ≤ k`, `topKSum k x` equals the sum of all coordinates of `x`. -/
theorem topKSum_all {k : ℕ} (hnk : n ≤ k) (x : EuclideanSpace ℝ (Fin n)) :
    topKSum k x = ∑ i : Fin n, x.ofLp i := by
  rw [topKSum_def, TauCeti.prefixSum_of_le hnk, TauCeti.sum_decSort]

/-- Every coordinate of `x` is bounded above by `topKSum 1 x`. -/
theorem le_topKSum_one (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    x.ofLp i ≤ topKSum 1 x := by
  have hn : 0 < n := i.pos
  rw [topKSum_def, TauCeti.prefixSum_succ hn, TauCeti.prefixSum_zero, zero_add]
  exact TauCeti.le_decSort_zero x.ofLp hn i

/-- In positive dimension `1 ≤ n`, `topKSum 1 x` is attained by at least one coordinate of `x`. -/
theorem exists_eq_topKSum_one (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ i : Fin n, x.ofLp i = topKSum 1 x := by
  refine ⟨Tuple.sortDesc x.ofLp ⟨0, hn⟩, ?_⟩
  rw [topKSum_def, TauCeti.prefixSum_succ hn, TauCeti.prefixSum_zero, zero_add,
    TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply]

/-- The sum of `x` over any `k`-element subset of `Fin n` is at most `topKSum k x`. -/
theorem sum_finset_le_topKSum {k : ℕ} {S : Finset (Fin n)} (hS : S.card = k)
    (x : EuclideanSpace ℝ (Fin n)) : ∑ i ∈ S, x.ofLp i ≤ topKSum k x := by
  subst hS; exact TauCeti.sum_le_prefixSum_decSort x.ofLp S

/-- For `k ≤ n`, `topKSum k x` is attained as the sum of `x` over a `k`-element subset of
`Fin n`. -/
theorem exists_finset_card_eq_topKSum {k : ℕ} (hkn : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ S : Finset (Fin n), S.card = k ∧ ∑ i ∈ S, x.ofLp i = topKSum k x := by
  refine ⟨(univ.filter fun i : Fin n ↦ i.1 < k).map (Tuple.sortDesc x.ofLp).toEmbedding,
    by rw [card_map, card_filter_lt hkn], ?_⟩
  rw [sum_map, topKSum_def, TauCeti.prefixSum_def, TauCeti.decSort_eq_comp_sortDesc]; rfl

@[simp, grind =] theorem topKSum_permVec (k : ℕ) (π : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : topKSum k (permVec π x) = topKSum k x :=
  congrArg (TauCeti.prefixSum k) (TauCeti.decSort_comp_perm x.ofLp π)
@[simp, grind =] theorem topKSum_sortedVec (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    topKSum k (sortedVec x) = topKSum k x := by
  rw [sortedVec_eq_permVec_sortDesc, topKSum_permVec]

/-- For `k ≤ n`, `topKSum k x` is attained by `inner ℝ w x` at a weight vector `w ∈ phiSet n k`. -/
theorem exists_mem_phiSet_inner_eq_topKSum {k : ℕ} (hkn : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ w ∈ phiSet n k, inner ℝ w x = topKSum k x := by
  let π := Tuple.sortDesc x.ofLp
  refine ⟨permVec π.symm (topOnesVec n k), ⟨fun i ↦ ?_, ?_⟩, ?_⟩
  · simp only [permVec_ofLp_apply, topOnesVec_ofLp_apply]
    split_ifs <;> constructor <;> norm_num
  · rw [sum_permVec]
    simp only [topOnesVec_ofLp_apply, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
      card_filter_lt hkn]
  · rw [← inner_permVec π, permVec_permVec_symm, ← sortedVec_eq_permVec_sortDesc,
      ← topKSum_eq_inner_topOnesVec]

private lemma inner_phiSet_le_mul_add_sum_max {k : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ phiSet n k) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    inner ℝ w x ≤ (k : ℝ) * t + ∑ i : Fin n, max (x.ofLp i - t) 0 := by
  rcases mem_phiSet_iff.mp hw with ⟨hbnd, hsum⟩
  have hsplit : inner ℝ w x =
      (∑ i : Fin n, w.ofLp i) * t + ∑ i : Fin n, w.ofLp i * (x.ofLp i - t) := by
    rw [PiLp.inner_apply, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]; ring
  rw [hsplit, hsum]
  refine add_le_add_right (sum_le_sum fun i _ ↦ ?_) ((k : ℝ) * t)
  calc w.ofLp i * (x.ofLp i - t)
      ≤ w.ofLp i * max (x.ofLp i - t) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (hbnd i).1
    _ ≤ 1 * max (x.ofLp i - t) 0 :=
        mul_le_mul_of_nonneg_right (hbnd i).2 (le_max_right _ _)
    _ = max (x.ofLp i - t) 0 := one_mul _

/-- For `1 ≤ k` and `k ≤ n`, the Rockafellar–Uryasev upper bound attains `topKSum k x` at the
`k`-th largest coordinate `(sortedVec x).ofLp ⟨k - 1, _⟩`. -/
theorem topKSum_eq_mul_kthSortedVal_add_sum_max {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    topKSum k x =
      (k : ℝ) * (sortedVec x).ofLp ⟨k - 1, by omega⟩ +
        ∑ i : Fin n, max (x.ofLp i - (sortedVec x).ofLp ⟨k - 1, by omega⟩) 0 := by
  set idx : Fin n := ⟨k - 1, by omega⟩
  have hidx : idx.1 = k - 1 := rfl
  set t := (sortedVec x).ofLp idx
  have hperm : ∑ i : Fin n, max (x.ofLp i - t) 0 =
      ∑ i : Fin n, max ((sortedVec x).ofLp i - t) 0 := by
    rw [sortedVec_eq_permVec_sortDesc]
    exact (Equiv.sum_comp (Tuple.sortDesc x.ofLp) fun j ↦ max (x.ofLp j - t) 0).symm
  have hmax : ∀ i : Fin n, max ((sortedVec x).ofLp i - t) 0 =
      if i.1 < k then (sortedVec x).ofLp i - t else 0 := fun i ↦ by
    split_ifs with hi
    · exact max_eq_left (sub_nonneg.mpr (antitone_sortedVec x (Fin.le_def.mpr (by omega))))
    · exact max_eq_right (sub_nonpos.mpr (antitone_sortedVec x (Fin.le_def.mpr (by omega))))
  have hsum_t : (∑ i : Fin n, if i.1 < k then t else 0) = (k : ℝ) * t := by
    simp only [← sum_filter, sum_const, card_filter_lt hkn, nsmul_eq_mul]
  have hsub : (∑ i : Fin n, if i.1 < k then (sortedVec x).ofLp i - t else 0) =
      (∑ i : Fin n, if i.1 < k then (sortedVec x).ofLp i else 0) -
        ∑ i : Fin n, if i.1 < k then t else 0 := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  rw [hperm, sum_congr rfl fun i _ ↦ hmax i, hsub, ← topKSum_eq_sum_lt, hsum_t]; ring

/-- Every weight vector `w ∈ phiSet n k` pairs with `x` to at most `topKSum k x`. -/
theorem inner_le_topKSum_of_mem_phiSet {k : ℕ} {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ phiSet n k)
    (x : EuclideanSpace ℝ (Fin n)) : inner ℝ w x ≤ topKSum k x := by
  rcases mem_phiSet_iff.mp hw with ⟨hbnd, hsum⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hw0 : ∀ i : Fin n, w.ofLp i = 0 := fun i ↦
      (sum_eq_zero_iff_of_nonneg fun j _ ↦ (hbnd j).1).mp (by simpa using hsum) i (mem_univ i)
    simp [PiLp.inner_apply, hw0]
  · have hkn_real : (k : ℝ) ≤ (n : ℝ) := by
      calc (k : ℝ) = ∑ i : Fin n, w.ofLp i := hsum.symm
        _ ≤ ∑ _i : Fin n, (1 : ℝ) := sum_le_sum fun i _ ↦ (hbnd i).2
        _ = (n : ℝ) := by simp
    rw [topKSum_eq_mul_kthSortedVal_add_sum_max hk (Nat.cast_le.mp hkn_real) x]
    exact inner_phiSet_le_mul_add_sum_max hw x _

/-- For `k ≤ n` and any threshold `t : ℝ`, `topKSum k x` is bounded above by
`(k : ℝ) * t + ∑ i, max (x.ofLp i - t) 0`. -/
theorem topKSum_le_mul_add_sum_max {k : ℕ} (hkn : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    topKSum k x ≤ (k : ℝ) * t + ∑ i : Fin n, max (x.ofLp i - t) 0 := by
  obtain ⟨w, hw, hwx⟩ := exists_mem_phiSet_inner_eq_topKSum hkn x
  exact hwx ▸ inner_phiSet_le_mul_add_sum_max hw x t

/-- Discrete uniform superquantile (Rockafellar–Uryasev) variational identity: for `1 ≤ k` and
`k ≤ n`, `topKSum k x / (k : ℝ)` is the infimum over `t : ℝ` of
`t + (1 / (k : ℝ)) * ∑ i, max (x.ofLp i - t) 0`. -/
theorem div_topKSum_eq_sInf {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    topKSum k x / (k : ℝ) =
      sInf (Set.range fun t : ℝ ↦ t + (1 / (k : ℝ)) * ∑ i : Fin n, max (x.ofLp i - t) 0) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  let g : ℝ → ℝ := fun t ↦ t + (1 / (k : ℝ)) * ∑ i : Fin n, max (x.ofLp i - t) 0
  have hleast : IsLeast (Set.range g) (topKSum k x / (k : ℝ)) := by
    refine ⟨⟨(sortedVec x).ofLp ⟨k - 1, by omega⟩, ?_⟩, ?_⟩
    · dsimp only [g]; rw [topKSum_eq_mul_kthSortedVal_add_sum_max hk hkn x]; field_simp
    · rintro _ ⟨t, rfl⟩
      dsimp only [g]; rw [div_le_iff₀ hk_pos]
      calc topKSum k x ≤ (k : ℝ) * t + ∑ i : Fin n, max (x.ofLp i - t) 0 :=
            topKSum_le_mul_add_sum_max hkn x t
        _ = (t + 1 / (k : ℝ) * ∑ i : Fin n, max (x.ofLp i - t) 0) * (k : ℝ) := by field_simp
  exact hleast.csInf_eq.symm

/-- Translation equivariance of `topKSum k` along `onesVec n` for `k ≤ n`. -/
theorem topKSum_add_smul_onesVec {k : ℕ} (hkn : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    topKSum k (x + c • onesVec n) = topKSum k x + (k : ℝ) * c := by
  rw [topKSum_eq_sum_lt, sortedVec_add_smul_onesVec, topKSum_eq_sum_lt]
  have hsplit : (∑ i : Fin n, if i.1 < k then ((sortedVec x).ofLp i + c) else 0) =
      (∑ i : Fin n, if i.1 < k then (sortedVec x).ofLp i else 0) +
        ∑ i : Fin n, if i.1 < k then c else 0 := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  have hc : (∑ i : Fin n, if i.1 < k then c else 0) = (k : ℝ) * c := by
    simp only [← sum_filter, sum_const, card_filter_lt hkn, nsmul_eq_mul]
  simpa [hc] using hsplit

/-- Positive homogeneity of `topKSum k` under nonnegative scaling. -/
theorem topKSum_smul_nonneg (k : ℕ) {c : ℝ} (hc : 0 ≤ c) (x : EuclideanSpace ℝ (Fin n)) :
    topKSum k (c • x) = c * topKSum k x := by
  rw [topKSum_eq_sum_lt, sortedVec_smul_nonneg hc, topKSum_eq_sum_lt, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- Subadditivity of `topKSum k` on `EuclideanSpace ℝ (Fin n)`. -/
theorem topKSum_add_le (k : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    topKSum k (x + y) ≤ topKSum k x + topKSum k y := by
  rcases le_total k n with hkn | hnk
  · obtain ⟨S, hScard, hSsum⟩ := exists_finset_card_eq_topKSum hkn (x + y)
    have hsplit : ∑ i ∈ S, (x + y).ofLp i = (∑ i ∈ S, x.ofLp i) + ∑ i ∈ S, y.ofLp i :=
      sum_add_distrib
    rw [← hSsum, hsplit]
    exact add_le_add (sum_finset_le_topKSum hScard x) (sum_finset_le_topKSum hScard y)
  · rw [topKSum_all hnk, topKSum_all hnk, topKSum_all hnk]
    exact le_of_eq sum_add_distrib

end TopKSumOps

/-- Convexity of `topKSum k` on `Set.univ : Set (EuclideanSpace ℝ (Fin n))`. -/
theorem convexOn_topKSum (n k : ℕ) : ConvexOn ℝ Set.univ (topKSum (n := n) k) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc topKSum k (a • x + b • y)
      ≤ topKSum k (a • x) + topKSum k (b • y) := topKSum_add_le k _ _
    _ = a * topKSum k x + b * topKSum k y := by
        rw [topKSum_smul_nonneg k ha, topKSum_smul_nonneg k hb]

/-- Global continuity of `topKSum k` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_topKSum (n k : ℕ) : Continuous (topKSum (n := n) k) := by
  have hub : ∀ z : EuclideanSpace ℝ (Fin n), topKSum k z ≤ ‖topOnesVec n k‖ * ‖z‖ := fun z ↦ by
    rw [topKSum_eq_inner_topOnesVec]
    exact (real_inner_le_norm (topOnesVec n k) (sortedVec z)).trans_eq (by rw [norm_sortedVec])
  have hlip : LipschitzWith (Real.toNNReal ‖topOnesVec n k‖) (topKSum (n := n) k) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.coe_toNNReal _ (norm_nonneg _), Real.dist_eq, dist_eq_norm]
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · have h1 : topKSum k x ≤ topKSum k (x - y) + topKSum k y := by
        simpa [sub_add_cancel] using topKSum_add_le k (x - y) y
      linarith [hub (x - y)]
    · have h2 : topKSum k y ≤ topKSum k (y - x) + topKSum k x := by
        simpa [sub_add_cancel] using topKSum_add_le k (y - x) x
      have hub' := hub (y - x); rw [norm_sub_rev] at hub'; linarith
  exact hlip.continuous

end TopKSum

/-! ### 3. Top-$k$-sum sublevel set and Euclidean projection -/

section SublevelSet

/-- The top-$k$-sum sublevel set `{x ∈ ℝ^n | topKSum k x ≤ r}`. -/
def topKSumBall (n k : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {x | topKSum k x ≤ r}
theorem topKSumBall_def (n k : ℕ) (r : ℝ) : topKSumBall n k r = {x | topKSum k x ≤ r} := rfl
@[simp, grind =] theorem mem_topKSumBall_iff {n k : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ topKSumBall n k r ↔ topKSum k x ≤ r := Iff.rfl

/-- `topKSumBall n k r` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_topKSumBall (n k : ℕ) (r : ℝ) : IsClosed (topKSumBall n k r) :=
  isClosed_le (continuous_topKSum n k) continuous_const

/-- `topKSumBall n k r` is complete in `EuclideanSpace ℝ (Fin n)`. -/
theorem isComplete_topKSumBall (n k : ℕ) (r : ℝ) : IsComplete (topKSumBall n k r) :=
  (isClosed_topKSumBall n k r).isComplete

/-- `topKSumBall n k r` is convex over `ℝ`. -/
theorem convex_topKSumBall (n k : ℕ) (r : ℝ) : Convex ℝ (topKSumBall n k r) := by
  simpa [topKSumBall_def] using (convexOn_topKSum n k).convex_le r

/-- For `1 ≤ k` and `k ≤ n`, `topKSumBall n k r` is nonempty for every budget `r : ℝ`, witnessed
by `(r / (k : ℝ)) • onesVec n`. -/
theorem nonempty_topKSumBall {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ) :
    (topKSumBall n k r).Nonempty := by
  refine ⟨(r / (k : ℝ)) • onesVec n, ?_⟩
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  rw [mem_topKSumBall_iff, show ((r / (k : ℝ)) • onesVec n) = 0 + (r / (k : ℝ)) • onesVec n by simp,
    topKSum_add_smul_onesVec hkn, topKSum_zero_right, zero_add, mul_div_cancel₀ r hk_ne]

end SublevelSet

section SublevelProjection

variable {n k : ℕ}

/-- Euclidean metric projection of `x₀ : EuclideanSpace ℝ (Fin n)` onto `topKSumBall n k r` for
`1 ≤ k` and `k ≤ n`. -/
noncomputable def projTopKSumBall (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  GameTheory.hilbertProjection (topKSumBall n k r) (nonempty_topKSumBall hk hkn r)
    (isComplete_topKSumBall n k r) (convex_topKSumBall n k r) x₀
theorem projTopKSumBall_def (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    projTopKSumBall hk hkn r x₀ =
      GameTheory.hilbertProjection (topKSumBall n k r) (nonempty_topKSumBall hk hkn r)
        (isComplete_topKSumBall n k r) (convex_topKSumBall n k r) x₀ := rfl

/-- `projTopKSumBall hk hkn r x₀` belongs to `topKSumBall n k r`. -/
theorem projTopKSumBall_mem (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    projTopKSumBall hk hkn r x₀ ∈ topKSumBall n k r :=
  GameTheory.hilbertProjection_mem _ _ _ _ x₀

/-- The top-$k$-sum of `projTopKSumBall hk hkn r x₀` is at most `r`. -/
theorem topKSum_projTopKSumBall_le (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : topKSum k (projTopKSumBall hk hkn r x₀) ≤ r :=
  projTopKSumBall_mem hk hkn r x₀

/-- Obtuse-angle variational inequality for `projTopKSumBall`: for every feasible
`y ∈ topKSumBall n k r`, `inner ℝ (x₀ - projTopKSumBall hk hkn r x₀)
(y - projTopKSumBall hk hkn r x₀) ≤ 0`. -/
theorem inner_projTopKSumBall_le_zero (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ topKSumBall n k r) :
    inner ℝ (x₀ - projTopKSumBall hk hkn r x₀) (y - projTopKSumBall hk hkn r x₀) ≤ 0 :=
  GameTheory.inner_hilbertProjection_le_zero _ _ _ x₀ hy

/-- Variational characterization of `projTopKSumBall`: `p = projTopKSumBall hk hkn r x₀` if and
only if `p ∈ topKSumBall n k r` and `inner ℝ (x₀ - p) (y - p) ≤ 0` for all
`y ∈ topKSumBall n k r`. -/
theorem eq_projTopKSumBall_iff (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ}
    {x₀ p : EuclideanSpace ℝ (Fin n)} :
    p = projTopKSumBall hk hkn r x₀ ↔
      p ∈ topKSumBall n k r ∧ ∀ y ∈ topKSumBall n k r, inner ℝ (x₀ - p) (y - p) ≤ 0 :=
  GameTheory.eq_hilbertProjection_iff _ _ _

/-- `projTopKSumBall hk hkn r x₀` minimizes the Euclidean distance to `x₀` over all points in
`topKSumBall n k r`. -/
theorem norm_sub_projTopKSumBall_le (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ topKSumBall n k r) :
    ‖x₀ - projTopKSumBall hk hkn r x₀‖ ≤ ‖x₀ - y‖ := by
  set p := projTopKSumBall hk hkn r x₀
  have hvi : inner ℝ (x₀ - p) (y - p) ≤ 0 := inner_projTopKSumBall_le_zero hk hkn r x₀ hy
  have hsplit : x₀ - y = (x₀ - p) - (y - p) := by abel
  have hsq : ‖x₀ - p‖ ^ 2 ≤ ‖x₀ - y‖ ^ 2 := by
    rw [hsplit, norm_sub_sq_real (x₀ - p) (y - p)]; nlinarith [sq_nonneg ‖y - p‖]
  nlinarith [norm_nonneg (x₀ - p), norm_nonneg (x₀ - y)]

/-- Any feasible input `x₀` (`topKSum k x₀ ≤ r`) equals its own projection onto
`topKSumBall n k r`. -/
theorem projTopKSumBall_eq_self (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : topKSum k x₀ ≤ r) :
    projTopKSumBall hk hkn r x₀ = x₀ :=
  GameTheory.hilbertProjection_eq_self _ _ _ hx₀

/-- Coordinate permutation equivariance of `projTopKSumBall`. -/
theorem projTopKSumBall_permVec (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ) (π : Equiv.Perm (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    projTopKSumBall hk hkn r (permVec π x₀) = permVec π (projTopKSumBall hk hkn r x₀) := by
  symm; rw [eq_projTopKSumBall_iff]
  set p := projTopKSumBall hk hkn r x₀
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [mem_topKSumBall_iff, topKSum_permVec]; exact topKSum_projTopKSumBall_le hk hkn r x₀
  · have hy' : permVec π.symm y ∈ topKSumBall n k r := by
      rw [mem_topKSumBall_iff, topKSum_permVec]; exact hy
    have hrew : y - permVec π p = permVec π (permVec π.symm y - p) := by
      rw [permVec_sub, permVec_permVec_symm]
    rw [← permVec_sub, hrew, inner_permVec]
    exact inner_projTopKSumBall_le_zero hk hkn r x₀ hy'

/-- Unsorting recovery of `projTopKSumBall hk hkn r x₀` from the projection of `sortedVec x₀`. -/
theorem projTopKSumBall_eq_permVec_sortedVec (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    projTopKSumBall hk hkn r x₀ =
      permVec (Tuple.sortDesc x₀.ofLp).symm (projTopKSumBall hk hkn r (sortedVec x₀)) := by
  rw [sortedVec_eq_permVec_sortDesc, projTopKSumBall_permVec, permVec_symm_permVec]

/-- Translation equivariance of `projTopKSumBall` along `onesVec n`. -/
theorem projTopKSumBall_add_smul_onesVec (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    projTopKSumBall hk hkn r (x₀ + c • onesVec n) =
      projTopKSumBall hk hkn (r - (k : ℝ) * c) x₀ + c • onesVec n := by
  symm; rw [eq_projTopKSumBall_iff]
  set p := projTopKSumBall hk hkn (r - (k : ℝ) * c) x₀
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [mem_topKSumBall_iff, topKSum_add_smul_onesVec hkn]
    linarith [topKSum_projTopKSumBall_le hk hkn (r - (k : ℝ) * c) x₀]
  · have hy' : y + (-c) • onesVec n ∈ topKSumBall n k (r - (k : ℝ) * c) := by
      rw [mem_topKSumBall_iff, topKSum_add_smul_onesVec hkn]
      linarith [mem_topKSumBall_iff.mp hy]
    have h1 : x₀ + c • onesVec n - (p + c • onesVec n) = x₀ - p := by abel
    have h2 : y - (p + c • onesVec n) = y + (-c) • onesVec n - p := by rw [neg_smul]; abel
    rw [h1, h2]; exact inner_projTopKSumBall_le_zero hk hkn (r - (k : ℝ) * c) x₀ hy'

/-- Shift reduction of `projTopKSumBall` from an arbitrary budget `r` to budget `0`. -/
theorem projTopKSumBall_eq_shift_zero (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    projTopKSumBall hk hkn r x₀ =
      projTopKSumBall hk hkn 0 (x₀ - (r / (k : ℝ)) • onesVec n) + (r / (k : ℝ)) • onesVec n := by
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have h := projTopKSumBall_add_smul_onesVec hk hkn r
    (x₀ - (r / (k : ℝ)) • onesVec n) (r / (k : ℝ))
  rwa [sub_add_cancel, mul_div_cancel₀ r hk_ne, sub_self] at h

end SublevelProjection

/-! ### 4. Order-structure breakpoints and three-block index partition -/

section IndexPartition

/-- Upper block `{i : Fin n | i.1 < k₀}` of the first `k₀` indices. -/
def alphaIdx (n k₀ : ℕ) : Finset (Fin n) := univ.filter fun i ↦ i.1 < k₀
theorem alphaIdx_def (n k₀ : ℕ) : alphaIdx n k₀ = univ.filter fun i ↦ i.1 < k₀ := rfl
@[simp, grind =] theorem mem_alphaIdx_iff {n k₀ : ℕ} {i : Fin n} :
    i ∈ alphaIdx n k₀ ↔ i.1 < k₀ := by simp [alphaIdx_def]

/-- Middle tie block `{i : Fin n | k₀ ≤ i.1 ∧ i.1 < k₁}` of indices between `k₀` and `k₁`. -/
def betaIdx (n k₀ k₁ : ℕ) : Finset (Fin n) := univ.filter fun i ↦ k₀ ≤ i.1 ∧ i.1 < k₁
theorem betaIdx_def (n k₀ k₁ : ℕ) :
    betaIdx n k₀ k₁ = univ.filter fun i ↦ k₀ ≤ i.1 ∧ i.1 < k₁ := rfl
@[simp, grind =] theorem mem_betaIdx_iff {n k₀ k₁ : ℕ} {i : Fin n} :
    i ∈ betaIdx n k₀ k₁ ↔ k₀ ≤ i.1 ∧ i.1 < k₁ := by simp [betaIdx_def]

/-- Lower tail block `{i : Fin n | k₁ ≤ i.1}` of indices from `k₁` onward. -/
def gammaIdx (n k₁ : ℕ) : Finset (Fin n) := univ.filter fun i ↦ k₁ ≤ i.1
theorem gammaIdx_def (n k₁ : ℕ) : gammaIdx n k₁ = univ.filter fun i ↦ k₁ ≤ i.1 := rfl
@[simp, grind =] theorem mem_gammaIdx_iff {n k₁ : ℕ} {i : Fin n} :
    i ∈ gammaIdx n k₁ ↔ k₁ ≤ i.1 := by simp [gammaIdx_def]

@[simp] theorem alphaIdx_zero (n : ℕ) : alphaIdx n 0 = ∅ := by ext i; simp
@[simp] theorem betaIdx_self (n k₀ : ℕ) : betaIdx n k₀ k₀ = ∅ := by ext i; simp

/-- Disjointness of `alphaIdx n k₀` and `betaIdx n k₀ k₁`. -/
theorem disjoint_alphaIdx_betaIdx (n k₀ k₁ : ℕ) : Disjoint (alphaIdx n k₀) (betaIdx n k₀ k₁) := by
  rw [disjoint_left]; intro i hiα hiβ
  rw [mem_alphaIdx_iff] at hiα; rw [mem_betaIdx_iff] at hiβ; omega

/-- Disjointness of `betaIdx n k₀ k₁` and `gammaIdx n k₁`. -/
theorem disjoint_betaIdx_gammaIdx (n k₀ k₁ : ℕ) : Disjoint (betaIdx n k₀ k₁) (gammaIdx n k₁) := by
  rw [disjoint_left]; intro i hiβ hiγ
  rw [mem_betaIdx_iff] at hiβ; rw [mem_gammaIdx_iff] at hiγ; omega

/-- Disjointness of `alphaIdx n k₀` and `gammaIdx n k₁` when `k₀ ≤ k₁`. -/
theorem disjoint_alphaIdx_gammaIdx {n k₀ k₁ : ℕ} (hk : k₀ ≤ k₁) :
    Disjoint (alphaIdx n k₀) (gammaIdx n k₁) := by
  rw [disjoint_left]; intro i hiα hiγ
  rw [mem_alphaIdx_iff] at hiα; rw [mem_gammaIdx_iff] at hiγ; omega

/-- For `k₀ ≤ k₁`, `alphaIdx n k₀ ∪ betaIdx n k₀ k₁ = alphaIdx n k₁`. -/
theorem alphaIdx_union_betaIdx {n k₀ k₁ : ℕ} (hk : k₀ ≤ k₁) :
    alphaIdx n k₀ ∪ betaIdx n k₀ k₁ = alphaIdx n k₁ := by
  ext i; simp only [mem_union, mem_alphaIdx_iff, mem_betaIdx_iff]; omega

/-- For `k₀ ≤ k₁`, `alphaIdx n k₀`, `betaIdx n k₀ k₁`, and `gammaIdx n k₁` cover `Finset.univ`. -/
theorem alphaIdx_union_betaIdx_union_gammaIdx {n k₀ k₁ : ℕ} (hk : k₀ ≤ k₁) :
    alphaIdx n k₀ ∪ betaIdx n k₀ k₁ ∪ gammaIdx n k₁ = univ := by
  rw [alphaIdx_union_betaIdx hk]
  ext i; simp only [mem_union, mem_alphaIdx_iff, mem_gammaIdx_iff, mem_univ, iff_true]; omega

/-- Three-block decomposition of a sum over `Fin n` along `alphaIdx`, `betaIdx`, and `gammaIdx`
when `k₀ ≤ k₁`. -/
theorem sum_univ_eq_add_alpha_beta_gamma {M : Type*} [AddCommMonoid M] {n k₀ k₁ : ℕ}
    (hk : k₀ ≤ k₁) (f : Fin n → M) :
    ∑ i : Fin n, f i =
      (∑ i ∈ alphaIdx n k₀, f i) + (∑ i ∈ betaIdx n k₀ k₁, f i) + (∑ i ∈ gammaIdx n k₁, f i) := by
  rw [← alphaIdx_union_betaIdx_union_gammaIdx hk, sum_union,
    sum_union (disjoint_alphaIdx_betaIdx _ _ _)]
  rw [alphaIdx_union_betaIdx hk]
  exact disjoint_alphaIdx_gammaIdx le_rfl

/-- Cardinality of `alphaIdx n k₀` when `k₀ ≤ n`. -/
theorem card_alphaIdx {n k₀ : ℕ} (hk₀ : k₀ ≤ n) : (alphaIdx n k₀).card = k₀ :=
  card_filter_lt hk₀

/-- Cardinality of `betaIdx n k₀ k₁` when `k₀ ≤ k₁` and `k₁ ≤ n`. -/
theorem card_betaIdx {n k₀ k₁ : ℕ} (hk₀₁ : k₀ ≤ k₁) (hk₁ : k₁ ≤ n) :
    (betaIdx n k₀ k₁).card = k₁ - k₀ := by
  have hunion := congrArg card (alphaIdx_union_betaIdx (n := n) hk₀₁)
  rw [card_union_of_disjoint (disjoint_alphaIdx_betaIdx n k₀ k₁),
    card_alphaIdx (hk₀₁.trans hk₁), card_alphaIdx hk₁] at hunion
  omega

/-- Cardinality of `gammaIdx n k₁` when `k₁ ≤ n`. -/
theorem card_gammaIdx {n k₁ : ℕ} (hk₁ : k₁ ≤ n) : (gammaIdx n k₁).card = n - k₁ := by
  have hunion : (alphaIdx n k₁ ∪ gammaIdx n k₁).card = (univ : Finset (Fin n)).card := by
    congr 1; simpa [betaIdx_self] using alphaIdx_union_betaIdx_union_gammaIdx (n := n) (le_refl k₁)
  rw [card_union_of_disjoint (disjoint_alphaIdx_gammaIdx le_rfl), card_alphaIdx hk₁,
    card_fin] at hunion
  omega

end IndexPartition

section Breakpoints

variable {n : ℕ}

private lemma eq_alphaIdx_card_of_downward {S : Finset (Fin n)}
    (hdown : ∀ ⦃i j : Fin n⦄, i ≤ j → j ∈ S → i ∈ S) : S = alphaIdx n S.card := by
  have hScard : S.card ≤ n := by simpa using card_le_univ S
  refine eq_of_subset_of_card_le (fun j hj ↦ ?_) (by rw [card_alphaIdx hScard])
  rw [mem_alphaIdx_iff]
  have hle := card_le_card (s := alphaIdx n (j.1 + 1)) (t := S) fun i hi ↦
    hdown (Fin.le_def.mpr (by rw [mem_alphaIdx_iff] at hi; omega)) hj
  rwa [card_alphaIdx j.isLt] at hle

/-- The `k`-th largest entry of `x : EuclideanSpace ℝ (Fin n)` (`0`-indexed at `k - 1` in
`sortedVec x`) for `1 ≤ k` and `k ≤ n`. -/
noncomputable def kthSortedVal (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ℝ := (sortedVec x).ofLp ⟨k - 1, by omega⟩
theorem kthSortedVal_def (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    kthSortedVal k hk hkn x = (sortedVec x).ofLp ⟨k - 1, by omega⟩ := rfl
@[simp, grind =] theorem kthSortedVal_permVec (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (π : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    kthSortedVal k hk hkn (permVec π x) = kthSortedVal k hk hkn x := by
  rw [kthSortedVal_def, kthSortedVal_def, sortedVec_permVec]
@[simp, grind =] theorem kthSortedVal_sortedVec (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    kthSortedVal k hk hkn (sortedVec x) = kthSortedVal k hk hkn x := by
  rw [kthSortedVal_def, kthSortedVal_def, sortedVec_sortedVec]

/-- Strict upper breakpoint `k₀` associated with `k` and `x`: the number of coordinates strictly
exceeding `kthSortedVal k hk hkn x`. -/
noncomputable def breakK0 (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) : ℕ :=
  (univ.filter fun i : Fin n ↦ kthSortedVal k hk hkn x < (sortedVec x).ofLp i).card
theorem breakK0_def (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    breakK0 k hk hkn x =
      (univ.filter fun i : Fin n ↦ kthSortedVal k hk hkn x < (sortedVec x).ofLp i).card := rfl

/-- Non-strict lower breakpoint `k₁` associated with `k` and `x`: the number of coordinates at
least `kthSortedVal k hk hkn x`. -/
noncomputable def breakK1 (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) : ℕ :=
  (univ.filter fun i : Fin n ↦ kthSortedVal k hk hkn x ≤ (sortedVec x).ofLp i).card
theorem breakK1_def (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    breakK1 k hk hkn x =
      (univ.filter fun i : Fin n ↦ kthSortedVal k hk hkn x ≤ (sortedVec x).ofLp i).card := rfl
@[simp, grind =] theorem breakK0_permVec (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (π : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    breakK0 k hk hkn (permVec π x) = breakK0 k hk hkn x := by
  rw [breakK0_def, breakK0_def, kthSortedVal_permVec, sortedVec_permVec]
@[simp, grind =] theorem breakK1_permVec (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (π : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    breakK1 k hk hkn (permVec π x) = breakK1 k hk hkn x := by
  rw [breakK1_def, breakK1_def, kthSortedVal_permVec, sortedVec_permVec]
@[simp, grind =] theorem breakK0_sortedVec (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    breakK0 k hk hkn (sortedVec x) = breakK0 k hk hkn x := by
  rw [breakK0_def, breakK0_def, kthSortedVal_sortedVec, sortedVec_sortedVec]
@[simp, grind =] theorem breakK1_sortedVec (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    breakK1 k hk hkn (sortedVec x) = breakK1 k hk hkn x := by
  rw [breakK1_def, breakK1_def, kthSortedVal_sortedVec, sortedVec_sortedVec]

private lemma filter_lt_eq_alphaIdx_breakK0 (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    (univ.filter fun i : Fin n ↦ kthSortedVal k hk hkn x < (sortedVec x).ofLp i) =
      alphaIdx n (breakK0 k hk hkn x) :=
  eq_alphaIdx_card_of_downward fun _ _ hij hj ↦ by
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact hj.trans_le (antitone_sortedVec x hij)

private lemma filter_le_eq_alphaIdx_breakK1 (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    (univ.filter fun i : Fin n ↦ kthSortedVal k hk hkn x ≤ (sortedVec x).ofLp i) =
      alphaIdx n (breakK1 k hk hkn x) :=
  eq_alphaIdx_card_of_downward fun _ _ hij hj ↦ by
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact hj.trans (antitone_sortedVec x hij)

/-- Characterization of indices below `breakK0`: `i.1 < breakK0 k hk hkn x` iff the `i`-th sorted
entry strictly exceeds `kthSortedVal k hk hkn x`. -/
theorem lt_breakK0_iff (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : i.1 < breakK0 k hk hkn x ↔ kthSortedVal k hk hkn x < (sortedVec x).ofLp i := by
  rw [← mem_alphaIdx_iff, ← filter_lt_eq_alphaIdx_breakK0]
  simp only [mem_filter, mem_univ, true_and]

private lemma lt_breakK1_iff (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : i.1 < breakK1 k hk hkn x ↔ kthSortedVal k hk hkn x ≤ (sortedVec x).ofLp i := by
  rw [← mem_alphaIdx_iff, ← filter_le_eq_alphaIdx_breakK1]
  simp only [mem_filter, mem_univ, true_and]

/-- Characterization of indices from `breakK1` onward: `breakK1 k hk hkn x ≤ i.1` iff the `i`-th
sorted entry is strictly below `kthSortedVal k hk hkn x`. -/
theorem breakK1_le_iff (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : breakK1 k hk hkn x ≤ i.1 ↔ (sortedVec x).ofLp i < kthSortedVal k hk hkn x := by
  rw [← not_lt, lt_breakK1_iff, not_le]

/-- Characterization of the tie block `breakK0 ≤ i.1 < breakK1`: those indices are precisely where
`(sortedVec x).ofLp i = kthSortedVal k hk hkn x`. -/
theorem mem_beta_break_iff (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    breakK0 k hk hkn x ≤ i.1 ∧ i.1 < breakK1 k hk hkn x ↔
      (sortedVec x).ofLp i = kthSortedVal k hk hkn x := by
  rw [← not_lt, lt_breakK0_iff, lt_breakK1_iff, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- The upper breakpoint `breakK0 k hk hkn x` is strictly less than `k`. -/
theorem breakK0_lt (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    breakK0 k hk hkn x < k := by
  let idx : Fin n := ⟨k - 1, by omega⟩
  have hidx : idx.1 = k - 1 := rfl
  have hnot : ¬ idx.1 < breakK0 k hk hkn x := by
    rw [lt_breakK0_iff, kthSortedVal_def]; exact lt_irrefl _
  omega

/-- The lower breakpoint `breakK1 k hk hkn x` is at least `k`. -/
theorem le_breakK1 (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    k ≤ breakK1 k hk hkn x := by
  let idx : Fin n := ⟨k - 1, by omega⟩
  have hidx : idx.1 = k - 1 := rfl
  have hlt : idx.1 < breakK1 k hk hkn x := by rw [lt_breakK1_iff, kthSortedVal_def]
  omega

/-- Ordering `breakK0 k hk hkn x < breakK1 k hk hkn x` between the two breakpoints. -/
theorem breakK0_lt_breakK1 (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    breakK0 k hk hkn x < breakK1 k hk hkn x :=
  (breakK0_lt k hk hkn x).trans_le (le_breakK1 k hk hkn x)

/-- The lower breakpoint `breakK1 k hk hkn x` is at most `n`. -/
theorem breakK1_le (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    breakK1 k hk hkn x ≤ n := by
  simpa [breakK1_def] using
    card_le_univ (univ.filter fun i : Fin n ↦ kthSortedVal k hk hkn x ≤ (sortedVec x).ofLp i)

/-- Uniqueness of the order-structure triple `(θ, k₀, k₁)`: if `k₀ < k ≤ k₁ ≤ n` and `(sortedVec x)`
is strictly above `θ` on `alphaIdx n k₀`, equal to `θ` on `betaIdx n k₀ k₁`, and strictly below
`θ` on `gammaIdx n k₁`, then `θ = kthSortedVal k hk hkn x`, `k₀ = breakK0 k hk hkn x`, and
`k₁ = breakK1 k hk hkn x`. -/
theorem eq_breakK0_and_eq_breakK1_of_order_structure {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) {k₀ k₁ : ℕ} {θ : ℝ}
    (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ ≤ n)
    (hα : ∀ i ∈ alphaIdx n k₀, θ < (sortedVec x).ofLp i)
    (hβ : ∀ i ∈ betaIdx n k₀ k₁, (sortedVec x).ofLp i = θ)
    (hγ : ∀ i ∈ gammaIdx n k₁, (sortedVec x).ofLp i < θ) :
    θ = kthSortedVal k hk hkn x ∧ k₀ = breakK0 k hk hkn x ∧ k₁ = breakK1 k hk hkn x := by
  let idx : Fin n := ⟨k - 1, by omega⟩
  have hidx : idx.1 = k - 1 := rfl
  have hθ : θ = kthSortedVal k hk hkn x := (hβ idx (mem_betaIdx_iff.mpr (by omega))).symm
  refine ⟨hθ, ?_, ?_⟩
  · have hset : (univ.filter fun i : Fin n ↦ kthSortedVal k hk hkn x < (sortedVec x).ofLp i) =
        alphaIdx n k₀ := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_alphaIdx_iff, ← hθ]
      refine ⟨fun hlt ↦ ?_, fun hi ↦ hα i (mem_alphaIdx_iff.mpr hi)⟩
      by_contra hge
      rcases lt_or_ge i.1 k₁ with hik₁ | hk₁i
      · linarith [hβ i (mem_betaIdx_iff.mpr ⟨by omega, hik₁⟩)]
      · linarith [hγ i (mem_gammaIdx_iff.mpr hk₁i)]
    rw [breakK0_def, hset, card_alphaIdx (by omega)]
  · have hset : (univ.filter fun i : Fin n ↦ kthSortedVal k hk hkn x ≤ (sortedVec x).ofLp i) =
        alphaIdx n k₁ := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_alphaIdx_iff, ← hθ]
      refine ⟨fun hle ↦ ?_, fun hi ↦ ?_⟩
      · by_contra hge; linarith [hγ i (mem_gammaIdx_iff.mpr (by omega))]
      · rcases lt_or_ge i.1 k₀ with hik₀ | hk₀i
        · exact (hα i (mem_alphaIdx_iff.mpr hik₀)).le
        · exact (hβ i (mem_betaIdx_iff.mpr ⟨hk₀i, hi⟩)).ge
    rw [breakK1_def, hset, card_alphaIdx hk₁n]

end Breakpoints

/-! ### 5. Boundary tightness, closed-form edge cases, and full-sum sign counterexample -/

section BoundaryAndEdgeCases

/-- When `x₀` violates the top-$k$-sum budget (`r < topKSum k x₀`), its Euclidean projection lies
on the boundary hyperplane `topKSum k (projTopKSumBall hk hkn r x₀) = r`. -/
theorem topKSum_projTopKSumBall_eq_of_lt {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hr : r < topKSum k x₀) :
    topKSum k (projTopKSumBall hk hkn r x₀) = r := by
  set p := projTopKSumBall hk hkn r x₀
  rcases lt_or_eq_of_le (topKSum_projTopKSumBall_le hk hkn r x₀) with hlt | heq
  · exfalso
    have hden : 0 < topKSum k x₀ - topKSum k p := by linarith
    have hnum : 0 < r - topKSum k p := by linarith
    set t : ℝ := min (1 / 2) ((r - topKSum k p) / (topKSum k x₀ - topKSum k p))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hnum hden)
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have h1t : 0 ≤ 1 - t := by linarith
    have ht_bound : t * (topKSum k x₀ - topKSum k p) ≤ r - topKSum k p :=
      (le_div_iff₀ hden).mp (min_le_right _ _)
    let y : EuclideanSpace ℝ (Fin n) := (1 - t) • p + t • x₀
    have hy_mem : y ∈ topKSumBall n k r := by
      rw [mem_topKSumBall_iff]
      have hconv := (convexOn_topKSum n k).2 (Set.mem_univ p) (Set.mem_univ x₀)
        h1t ht_pos.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hconv; linarith
    have hvi : inner ℝ (x₀ - p) (y - p) ≤ 0 := inner_projTopKSumBall_le_zero hk hkn r x₀ hy_mem
    have hdiff : y - p = t • (x₀ - p) := by
      dsimp only [y]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [hdiff, real_inner_smul_right, real_inner_self_eq_norm_sq] at hvi
    have hnorm0 : ‖x₀ - p‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hvi ht_pos
    have hp_eq : x₀ = p :=
      sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x₀ - p)]))
    rw [hp_eq] at hr; linarith
  · exact heq

/-- Closed-form Euclidean projection onto `topKSumBall n 1 r` for any `1 ≤ n` and `r : ℝ`:
each coordinate is clipped above at `r`. -/
theorem projTopKSumBall_one {n : ℕ} (hn : 1 ≤ n) (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    projTopKSumBall (le_refl 1) hn r x₀ = WithLp.toLp 2 (fun i ↦ min (x₀.ofLp i) r) := by
  symm; rw [eq_projTopKSumBall_iff]
  set p : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ min (x₀.ofLp i) r)
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [mem_topKSumBall_iff]
    obtain ⟨i, hi⟩ := exists_eq_topKSum_one hn p
    exact hi ▸ min_le_right (x₀.ofLp i) r
  · rw [PiLp.inner_apply]
    refine sum_nonpos fun i _ ↦ ?_
    have hyi : y.ofLp i ≤ r := (le_topKSum_one y i).trans (mem_topKSumBall_iff.mp hy)
    simp only [WithLp.ofLp_sub, Pi.sub_apply, p, RCLike.inner_apply, conj_trivial]
    rcases le_total (x₀.ofLp i) r with hle | hge
    · simp [min_eq_left hle]
    · rw [min_eq_right hge]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hyi) (sub_nonneg.mpr hge)

/-- Closed-form Euclidean projection onto `topKSumBall n n r` when `1 ≤ n` and `x₀` is infeasible
(`r < topKSum n x₀`). -/
theorem projTopKSumBall_full_of_lt {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hr : r < topKSum n x₀) :
    projTopKSumBall hn (le_refl n) r x₀ =
      x₀ - (((∑ i : Fin n, x₀.ofLp i) - r) / (n : ℝ)) • onesVec n := by
  symm; rw [eq_projTopKSumBall_iff]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set s := ∑ i : Fin n, x₀.ofLp i
  set c := (s - r) / (n : ℝ)
  set p := x₀ - c • onesVec n
  have hs : topKSum n x₀ = s := topKSum_all (le_refl n) x₀
  have hc_nonneg : 0 ≤ c := div_nonneg (by linarith) hn_pos.le
  have hp_sum : ∑ i : Fin n, p.ofLp i = r := by
    simp only [p, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
      onesVec_ofLp_apply, smul_eq_mul, mul_one, sum_sub_distrib, sum_const, card_fin,
      nsmul_eq_mul]
    calc s - (n : ℝ) * ((s - r) / (n : ℝ)) = s - (s - r) := by rw [mul_div_cancel₀ _ hn_ne]
      _ = r := by ring
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [mem_topKSumBall_iff, topKSum_all (le_refl n), hp_sum]
  · have hy_sum : ∑ i : Fin n, y.ofLp i ≤ r :=
      (topKSum_all (le_refl n) y).symm.trans_le (mem_topKSumBall_iff.mp hy)
    have hdiff : x₀ - p = c • onesVec n := by dsimp only [p]; abel
    rw [hdiff, real_inner_smul_left, inner_onesVec_left]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, sum_sub_distrib, hp_sum]
    exact mul_nonpos_of_nonneg_of_nonpos hc_nonneg (sub_nonpos.mpr hy_sum)

/-- Concrete `Fin 2` witness (`x₀ = onesVec 2`, `r = 0`) showing that for an infeasible vector in
the full-sum case `k = n`, subtracting `((r - ∑ i, x₀_i) / n) • onesVec n` (with reversed numerator
sign) yields a point outside `topKSumBall 2 2 0` and distinct from `projTopKSumBall`. -/
theorem exists_infeasible_fullSum_reversed_sign_not_mem :
    ∃ x₀ : EuclideanSpace ℝ (Fin 2),
      0 < topKSum 2 x₀ ∧
        x₀ - (((0 : ℝ) - ∑ i : Fin 2, x₀.ofLp i) / (2 : ℝ)) • onesVec 2 ∉
          topKSumBall 2 2 0 ∧
        x₀ - (((0 : ℝ) - ∑ i : Fin 2, x₀.ofLp i) / (2 : ℝ)) • onesVec 2 ≠
          projTopKSumBall (Nat.le_add_left 1 1) (le_refl 2) 0 x₀ := by
  refine ⟨onesVec 2, ?_, ?_, ?_⟩
  · rw [topKSum_all (le_refl 2)]; norm_num [Fin.sum_univ_two]
  · rw [mem_topKSumBall_iff, topKSum_all (le_refl 2)]; norm_num [Fin.sum_univ_two]
  · intro heq
    have hmem : onesVec 2 - (((0 : ℝ) - ∑ i : Fin 2, (onesVec 2).ofLp i) / (2 : ℝ)) • onesVec 2 ∈
        topKSumBall 2 2 0 :=
      heq.symm ▸ projTopKSumBall_mem (Nat.le_add_left 1 1) (le_refl 2) 0 (onesVec 2)
    rw [mem_topKSumBall_iff, topKSum_all (le_refl 2)] at hmem
    norm_num [Fin.sum_univ_two] at hmem

end BoundaryAndEdgeCases

end Papers.arxiv_2310_07224
