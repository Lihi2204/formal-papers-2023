module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirudh Rayas, Rajasekhar Anguluri, Jiajun
   Cheng, and Gautam Dasarathy, "Differential Analysis for Networks Obeying Conservation Laws",
   arXiv:2302.00002 (v1), https://arxiv.org/abs/2302.00002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import PaperLib.Combinatorics.MatrixTree.Laplacian

/-!
# Conservation Laws and Grounded Laplacians on Weighted Graphs

This module formalizes Section 2 (`\label{sec:format}`, lines 244–252) of Anirudh Rayas,
Rajasekhar Anguluri, Jiajun Cheng, and Gautam Dasarathy, *"Differential Analysis for Networks
Obeying Conservation Laws"* (`arXiv:2302.00002v1`), connecting unreduced and reduced graph
Laplacians to `SimpleGraph.weightedLapMatrix`, `SimpleGraph.groundedLapMatrix`, and
`SimpleGraph.lapMatrix`.

## Main declarations

- **Unreduced and reduced graph Laplacians**:
  `Papers.«arxiv-2302.00002».unreducedLaplacian`,
  `Papers.«arxiv-2302.00002».unreducedLaplacian_eq_weightedLapMatrix`,
  `Papers.«arxiv-2302.00002».unreducedLaplacian_eq_lapMatrix`,
  `Papers.«arxiv-2302.00002».unreducedLaplacian_adj_iff_ne_zero`,
  `Papers.«arxiv-2302.00002».posSemidef_unreducedLaplacian`,
  `Papers.«arxiv-2302.00002».reducedLaplacian`,
  `Papers.«arxiv-2302.00002».reducedLaplacian_eq_groundedLapMatrix`,
  `Papers.«arxiv-2302.00002».sub_reducedLaplacian_ne_zero_iff`,
  `Papers.«arxiv-2302.00002».posSemidef_reducedLaplacian`,
  `Papers.«arxiv-2302.00002».posDef_reducedLaplacian_of_connected`,
  `Papers.«arxiv-2302.00002».isUnit_reducedLaplacian_of_connected`.
- **Conservation balance equations**:
  `Papers.«arxiv-2302.00002».SatisfiesConservationLaw`,
  `Papers.«arxiv-2302.00002».sum_eq_zero_of_satisfiesConservationLaw_unreduced`,
  `Papers.«arxiv-2302.00002».eq_inv_mulVec_of_satisfiesConservationLaw`.

## Source correspondence

- `Template.tex` (`arXiv:2302.00002v1`):
  - Section 2 (`\label{sec:format}`, lines 244–252): `unreducedLaplacian`,
    `unreducedLaplacian_adj_iff_ne_zero`, `reducedLaplacian`,
    `posDef_reducedLaplacian_of_connected`, `isUnit_reducedLaplacian_of_connected`,
    `SatisfiesConservationLaw`, `eq_inv_mulVec_of_satisfiesConservationLaw`.
-/

public section

namespace Papers.arxiv_2302_00002

open scoped BigOperators Matrix

/-! ### Graph Laplacians and Conservation Laws -/

section GraphLaplacian

/-- The unreduced `(p + 1) × (p + 1)` weighted graph Laplacian `L` associated to an edge-weight
matrix `a : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ`, with `L i j = -a i j` for `i ≠ j` and
`L i i = ∑ k ∈ Finset.univ.erase i, a i k`. -/
def unreducedLaplacian {p : ℕ} (a : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = j then ∑ k ∈ Finset.univ.erase i, a i k else -a i j

/-- Definitional formula for `unreducedLaplacian`. -/
theorem unreducedLaplacian_def {p : ℕ} (a : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :
    unreducedLaplacian a =
      Matrix.of fun i j ↦ if i = j then ∑ k ∈ Finset.univ.erase i, a i k else -a i j := by
  rfl

@[simp, grind =]
theorem unreducedLaplacian_apply_same {p : ℕ}
    (a : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (i : Fin (p + 1)) :
    unreducedLaplacian a i i = ∑ k ∈ Finset.univ.erase i, a i k := by
  simp [unreducedLaplacian]

@[simp, grind =]
theorem unreducedLaplacian_apply_of_ne {p : ℕ}
    (a : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) {i j : Fin (p + 1)} (hij : i ≠ j) :
    unreducedLaplacian a i j = -a i j := by
  simp [unreducedLaplacian, hij]

/-- If the edge-weight matrix `a` is symmetric, then `unreducedLaplacian a` is symmetric. -/
theorem isSymm_unreducedLaplacian {p : ℕ}
    {a : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (ha : a.IsSymm) :
    (unreducedLaplacian a).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij, ha.apply j i]

/-- For distinct vertices `i ≠ j`, `unreducedLaplacian a i j ≠ 0` if and only if `a i j ≠ 0`. -/
theorem unreducedLaplacian_ne_zero_iff {p : ℕ}
    (a : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) {i j : Fin (p + 1)} (hij : i ≠ j) :
    unreducedLaplacian a i j ≠ 0 ↔ a i j ≠ 0 := by
  simp [hij]

/-- When off-diagonal nonzero weights encode graph adjacency (`G.Adj u v ↔ a u v ≠ 0` for `u ≠ v`),
distinct vertices `i ≠ j` are adjacent in `G` if and only if `unreducedLaplacian a i j ≠ 0`. -/
theorem unreducedLaplacian_adj_iff_ne_zero {p : ℕ} (G : SimpleGraph (Fin (p + 1)))
    {a : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hsupp : ∀ u v, u ≠ v → (G.Adj u v ↔ a u v ≠ 0))
    {i j : Fin (p + 1)} (hij : i ≠ j) :
    G.Adj i j ↔ unreducedLaplacian a i j ≠ 0 :=
  (hsupp i j hij).trans (unreducedLaplacian_ne_zero_iff a hij).symm

/-- For symmetric weights `a` supported on `G : SimpleGraph (Fin (p + 1))`, `unreducedLaplacian a`
coincides with `SimpleGraph.weightedLapMatrix G (fun u v ↦ a u v)`. -/
theorem unreducedLaplacian_eq_weightedLapMatrix {p : ℕ} (G : SimpleGraph (Fin (p + 1)))
    {a : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (ha : a.IsSymm)
    (hsupp : ∀ u v, u ≠ v → ¬ G.Adj u v → a u v = 0) :
    unreducedLaplacian a = G.weightedLapMatrix (fun u v ↦ a u v) := by
  classical
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [unreducedLaplacian_apply_same, SimpleGraph.weightedLapMatrix_apply_same,
      ← Finset.add_sum_erase Finset.univ (fun k ↦ if G.Adj k i then a k i else 0)
        (Finset.mem_univ i)]
    simp only [G.loopless.irrefl i, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    by_cases hadj : G.Adj k i
    · simp [hadj, ha.apply i k]
    · simp [hadj, hsupp i k hki.symm (fun h ↦ hadj h.symm)]
  · rw [unreducedLaplacian_apply_of_ne a hij,
      SimpleGraph.weightedLapMatrix_apply_of_ne G (fun u v ↦ a u v) hij]
    by_cases hadj : G.Adj i j
    · simp [hadj]
    · simp [hadj, hsupp i j hij hadj]

/-- For unit weights on `G : SimpleGraph (Fin (p + 1))`, `unreducedLaplacian` coincides with
Mathlib's unweighted Laplacian `G.lapMatrix ℝ`. -/
theorem unreducedLaplacian_eq_lapMatrix {p : ℕ} (G : SimpleGraph (Fin (p + 1)))
    [DecidableRel G.Adj] :
    unreducedLaplacian (Matrix.of fun i j ↦ if G.Adj i j then (1 : ℝ) else 0) =
      G.lapMatrix ℝ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [unreducedLaplacian_apply_same, SimpleGraph.lapMatrix, Matrix.sub_apply,
      SimpleGraph.degMatrix, Matrix.diagonal_apply_eq, SimpleGraph.adjMatrix_apply]
    simp only [Matrix.of_apply, Finset.sum_erase_eq_sub (Finset.mem_univ i),
      G.loopless.irrefl i, ↓reduceIte, sub_zero, SimpleGraph.degree, Finset.sum_boole]
    congr 2
    ext k
    simp [SimpleGraph.mem_neighborFinset]
  · rw [unreducedLaplacian_apply_of_ne _ hij, SimpleGraph.lapMatrix, Matrix.sub_apply,
      SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ hij, zero_sub, SimpleGraph.adjMatrix_apply]
    simp

/-- The constant all-ones vector lies in the kernel of `unreducedLaplacian a`. -/
theorem unreducedLaplacian_mulVec_ones {p : ℕ}
    (a : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :
    unreducedLaplacian a *ᵥ (fun _ ↦ 1) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ unreducedLaplacian a i j) (Finset.mem_univ i),
    unreducedLaplacian_apply_same]
  have hrest : ∑ j ∈ Finset.univ.erase i, unreducedLaplacian a i j =
      -∑ j ∈ Finset.univ.erase i, a i j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact unreducedLaplacian_apply_of_ne a (Finset.ne_of_mem_erase hj).symm
  rw [hrest, add_neg_cancel]

private lemma sum_erase_eq_sum_ite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (f : ι → ℝ) :
    (∑ j ∈ Finset.univ.erase i, f j) = ∑ j : ι, if i = j then 0 else f j := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if i = j then 0 else f j)
    (Finset.mem_univ i)]
  simp only [↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp [(Finset.ne_of_mem_erase hj).symm]

/-- Quadratic-form identity for the unreduced graph Laplacian: for symmetric `a`,
`x ⬝ᵥ (unreducedLaplacian a *ᵥ x) = (1 / 2) * ∑ i, ∑ j, a i j * (x i - x j) ^ 2`. -/
theorem dotProduct_mulVec_unreducedLaplacian {p : ℕ}
    {a : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (ha : a.IsSymm) (x : Fin (p + 1) → ℝ) :
    x ⬝ᵥ (unreducedLaplacian a *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), a i j * (x i - x j) ^ 2 := by
  have hL : x ⬝ᵥ (unreducedLaplacian a *ᵥ x) =
      ∑ i : Fin (p + 1), (∑ j ∈ Finset.univ.erase i, a i j * (x i) ^ 2 -
        ∑ j ∈ Finset.univ.erase i, a i j * x i * x j) := by
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ unreducedLaplacian a i j * x j)
      (Finset.mem_univ i), unreducedLaplacian_apply_same, Finset.sum_mul, mul_add]
    have hdiag_term : x i * ∑ j ∈ Finset.univ.erase i, a i j * x i =
        ∑ j ∈ Finset.univ.erase i, a i j * (x i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hneg : (x i * ∑ j ∈ Finset.univ.erase i, unreducedLaplacian a i j * x j) =
        -∑ j ∈ Finset.univ.erase i, a i j * x i * x j := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [unreducedLaplacian_apply_of_ne a (Finset.ne_of_mem_erase hj).symm]
      ring
    rw [hdiag_term, hneg, ← sub_eq_add_neg]
  have hdiag : ∀ i : Fin (p + 1),
      (∑ j : Fin (p + 1), a i j * (x i - x j) ^ 2) =
        ∑ j ∈ Finset.univ.erase i, a i j * (x i - x j) ^ 2 := fun i ↦ by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ a i j * (x i - x j) ^ 2)
      (Finset.mem_univ i), sub_self, sq, mul_zero, mul_zero, zero_add]
  have hswap : (∑ i : Fin (p + 1), ∑ j ∈ Finset.univ.erase i, a i j * (x j) ^ 2) =
      ∑ i : Fin (p + 1), ∑ j ∈ Finset.univ.erase i, a i j * (x i) ^ 2 := by
    simp_rw [sum_erase_eq_sum_ite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, Ne.symm hij, ↓reduceIte, ha.apply j i]
  rw [hL]
  simp_rw [hdiag]
  have hexp : ∀ i j : Fin (p + 1),
      a i j * (x i - x j) ^ 2 = a i j * (x i) ^ 2 + a i j * (x j) ^ 2 - 2 * (a i j * x i * x j) :=
    fun i j ↦ by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hswap]
  ring

/-- For symmetric nonnegative edge weights `a`, `unreducedLaplacian a` is positive semidefinite. -/
theorem posSemidef_unreducedLaplacian {p : ℕ}
    {a : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (ha : a.IsSymm) (ha_nonneg : ∀ i j, 0 ≤ a i j) :
    (unreducedLaplacian a).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isSymm_unreducedLaplacian ha, fun x ↦ ?_⟩
  simpa [dotProduct_mulVec_unreducedLaplacian ha x] using
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (ha_nonneg i j) (sq_nonneg _))

/-- The reduced `p × p` grounded Laplacian `B^*` obtained by deleting reference node `0` and its
incident edges from `unreducedLaplacian a`. -/
def reducedLaplacian {p : ℕ} (a : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (unreducedLaplacian a).submatrix Fin.succ Fin.succ

/-- Definitional formula for `reducedLaplacian`. -/
theorem reducedLaplacian_def {p : ℕ} (a : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :
    reducedLaplacian a = (unreducedLaplacian a).submatrix Fin.succ Fin.succ := by
  rfl

@[simp, grind =]
theorem reducedLaplacian_apply_same {p : ℕ}
    (a : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (i : Fin p) :
    reducedLaplacian a i i =
      a i.succ 0 + ∑ j ∈ Finset.univ.erase i, a i.succ j.succ := by
  rw [reducedLaplacian, Matrix.submatrix_apply, unreducedLaplacian_apply_same,
    sum_erase_eq_sum_ite, sum_erase_eq_sum_ite, Fin.sum_univ_succ]
  simp [Fin.succ_inj]

@[simp, grind =]
theorem reducedLaplacian_apply_of_ne {p : ℕ}
    (a : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) {i j : Fin p} (hij : i ≠ j) :
    reducedLaplacian a i j = -a i.succ j.succ := by
  rw [reducedLaplacian, Matrix.submatrix_apply,
    unreducedLaplacian_apply_of_ne a (mt Fin.succ_inj.mp hij)]

/-- If `a` is symmetric, then `reducedLaplacian a` is symmetric. -/
theorem isSymm_reducedLaplacian {p : ℕ}
    {a : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (ha : a.IsSymm) :
    (reducedLaplacian a).IsSymm :=
  (isSymm_unreducedLaplacian ha).submatrix Fin.succ

/-- For distinct reduced nodes `i ≠ j`, `reducedLaplacian a i j ≠ 0` iff `a i.succ j.succ ≠ 0`. -/
theorem reducedLaplacian_ne_zero_iff {p : ℕ}
    (a : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) {i j : Fin p} (hij : i ≠ j) :
    reducedLaplacian a i j ≠ 0 ↔ a i.succ j.succ ≠ 0 := by
  simp [hij]

/-- Off-diagonal entries of the difference `reducedLaplacian a₂ - reducedLaplacian a₁` are nonzero
if and only if the corresponding edge weights between reduced nodes differ. -/
theorem sub_reducedLaplacian_ne_zero_iff {p : ℕ}
    (a₁ a₂ : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) {i j : Fin p} (hij : i ≠ j) :
    (reducedLaplacian a₂ - reducedLaplacian a₁) i j ≠ 0 ↔
      a₂ i.succ j.succ ≠ a₁ i.succ j.succ := by
  rw [Matrix.sub_apply, reducedLaplacian_apply_of_ne a₂ hij, reducedLaplacian_apply_of_ne a₁ hij]
  exact not_iff_not.mpr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For symmetric weights `a` supported on `G : SimpleGraph (Fin (p + 1))`, `reducedLaplacian a`
coincides with `SimpleGraph.groundedLapMatrix` on the induced subgraph `G.comap Fin.succ` with
grounding weights `i ↦ a i.succ 0`. -/
theorem reducedLaplacian_eq_groundedLapMatrix {p : ℕ} (G : SimpleGraph (Fin (p + 1)))
    {a : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (ha : a.IsSymm)
    (hsupp : ∀ u v, u ≠ v → ¬ G.Adj u v → a u v = 0) :
    reducedLaplacian a =
      (G.comap Fin.succ).groundedLapMatrix (fun i j ↦ a i.succ j.succ) (fun i ↦ a i.succ 0) := by
  classical
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [reducedLaplacian_apply_same, SimpleGraph.groundedLapMatrix_apply_same, add_comm]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ
      (fun k : Fin p ↦ if (G.comap Fin.succ).Adj k i then a k.succ i.succ else 0)
      (Finset.mem_univ i)]
    simp only [(G.comap Fin.succ).loopless.irrefl i, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    by_cases hadj : G.Adj k.succ i.succ
    · simp [SimpleGraph.comap_adj, hadj, ha.apply i.succ k.succ]
    · simp [SimpleGraph.comap_adj, hadj,
        hsupp i.succ k.succ (mt Fin.succ_inj.mp hki.symm) (fun h ↦ hadj h.symm)]
  · rw [reducedLaplacian_apply_of_ne a hij, SimpleGraph.groundedLapMatrix_apply_of_ne _ _ _ hij,
      SimpleGraph.weightedLapMatrix_apply_of_ne _ _ hij]
    by_cases hadj : G.Adj i.succ j.succ
    · simp [SimpleGraph.comap_adj, hadj]
    · simp [SimpleGraph.comap_adj, hadj, hsupp i.succ j.succ (mt Fin.succ_inj.mp hij) hadj]

private lemma dotProduct_mulVec_reducedLaplacian_eq_unreduced {p : ℕ}
    (a : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (y : Fin p → ℝ) :
    y ⬝ᵥ (reducedLaplacian a *ᵥ y) =
      (Fin.cases 0 y : Fin (p + 1) → ℝ) ⬝ᵥ
        (unreducedLaplacian a *ᵥ (Fin.cases 0 y : Fin (p + 1) → ℝ)) := by
  rw [dotProduct, dotProduct, Fin.sum_univ_succ, Fin.cases_zero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.cases_succ]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cases_zero, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.cases_succ, reducedLaplacian, Matrix.submatrix_apply]

/-- Quadratic-form formula for the reduced Laplacian:
`y ⬝ᵥ (reducedLaplacian a *ᵥ y) = ∑ i, a i.succ 0 * (y i) ^ 2 +
(1 / 2) * ∑ i, ∑ j, a i.succ j.succ * (y i - y j) ^ 2`. -/
theorem dotProduct_mulVec_reducedLaplacian {p : ℕ}
    {a : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (ha : a.IsSymm) (y : Fin p → ℝ) :
    y ⬝ᵥ (reducedLaplacian a *ᵥ y) =
      ∑ i : Fin p, a i.succ 0 * (y i) ^ 2 +
        (1 / 2 : ℝ) * ∑ i : Fin p, ∑ j : Fin p, a i.succ j.succ * (y i - y j) ^ 2 := by
  rw [dotProduct_mulVec_reducedLaplacian_eq_unreduced, dotProduct_mulVec_unreducedLaplacian ha]
  set x : Fin (p + 1) → ℝ := Fin.cases 0 y
  have houter : (∑ u : Fin (p + 1), ∑ v : Fin (p + 1), a u v * (x u - x v) ^ 2) =
      2 * ∑ i : Fin p, a i.succ 0 * (y i) ^ 2 +
        ∑ i : Fin p, ∑ j : Fin p, a i.succ j.succ * (y i - y j) ^ 2 := by
    rw [Fin.sum_univ_succ]
    have h0 : (∑ v : Fin (p + 1), a 0 v * (x 0 - x v) ^ 2) =
        ∑ j : Fin p, a j.succ 0 * (y j) ^ 2 := by
      rw [Fin.sum_univ_succ, sub_self, sq, mul_zero, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [x, ha.apply 0 j.succ]
    have hrest : (∑ i : Fin p, ∑ v : Fin (p + 1), a i.succ v * (x i.succ - x v) ^ 2) =
        ∑ i : Fin p, a i.succ 0 * (y i) ^ 2 +
          ∑ i : Fin p, ∑ j : Fin p, a i.succ j.succ * (y i - y j) ^ 2 := by
      have hterm : ∀ i : Fin p,
          (∑ v : Fin (p + 1), a i.succ v * (x i.succ - x v) ^ 2) =
            a i.succ 0 * (y i) ^ 2 + ∑ j : Fin p, a i.succ j.succ * (y i - y j) ^ 2 :=
        fun i ↦ by
        rw [Fin.sum_univ_succ]
        simp [x]
      simp_rw [hterm, Finset.sum_add_distrib]
    rw [h0, hrest]
    ring
  rw [houter]
  ring

/-- For symmetric nonnegative edge weights `a`, `reducedLaplacian a` is positive semidefinite. -/
theorem posSemidef_reducedLaplacian {p : ℕ}
    {a : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (ha : a.IsSymm) (ha_nonneg : ∀ u v, 0 ≤ a u v) :
    (reducedLaplacian a).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isSymm_reducedLaplacian ha, fun y ↦ ?_⟩
  simpa [dotProduct_mulVec_reducedLaplacian ha y] using
    add_nonneg
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha_nonneg i.succ 0) (sq_nonneg _))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (ha_nonneg i.succ j.succ) (sq_nonneg _)))

/-- When the underlying graph `G` on `Fin (p + 1)` is connected and every edge of `G` has strictly
positive weight (`∀ u v, G.Adj u v → 0 < a u v`), deleting reference node `0` yields a strictly
positive definite reduced Laplacian `reducedLaplacian a`. -/
theorem posDef_reducedLaplacian_of_connected {p : ℕ} (G : SimpleGraph (Fin (p + 1)))
    (hG : G.Connected) {a : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (ha : a.IsSymm)
    (ha_nonneg : ∀ u v, 0 ≤ a u v) (ha_pos : ∀ u v, G.Adj u v → 0 < a u v) :
    (reducedLaplacian a).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isSymm_reducedLaplacian ha, fun y hy ↦ ?_⟩
  have hpsd : 0 ≤ y ⬝ᵥ (reducedLaplacian a *ᵥ y) := by
    simpa using (posSemidef_reducedLaplacian ha ha_nonneg).dotProduct_mulVec_nonneg y
  refine lt_of_le_of_ne hpsd fun hzero ↦ hy ?_
  set x : Fin (p + 1) → ℝ := Fin.cases 0 y
  have hquad : (∑ u : Fin (p + 1), ∑ v : Fin (p + 1), a u v * (x u - x v) ^ 2) = 0 := by
    have h1 := dotProduct_mulVec_reducedLaplacian_eq_unreduced a y
    rw [dotProduct_mulVec_unreducedLaplacian ha] at h1
    simp only [star_trivial] at hzero
    linarith
  have hadj_eq : ∀ {u v : Fin (p + 1)}, G.Adj u v → x u = x v := by
    intro u v huv
    have hterm_nonneg : ∀ r s : Fin (p + 1), 0 ≤ a r s * (x r - x s) ^ 2 := fun r s ↦
      mul_nonneg (ha_nonneg r s) (sq_nonneg _)
    have hrow : (∑ s : Fin (p + 1), a u s * (x u - x s) ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
        Finset.sum_nonneg fun s _ ↦ hterm_nonneg r s).mp hquad u (Finset.mem_univ u)
    have hcell : a u v * (x u - x v) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ hterm_nonneg u s).mp hrow v
        (Finset.mem_univ v)
    rcases mul_eq_zero.mp hcell with ha0 | hdiff0
    · exact absurd ha0 (ha_pos u v huv).ne'
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff0)
  have hwalk_eq : ∀ {u v : Fin (p + 1)}, G.Walk u v → x u = x v := by
    intro u v w
    induction w with
    | nil => rfl
    | @cons a b c hab _ ih => exact (hadj_eq hab).trans ih
  ext i
  exact (hwalk_eq (hG.preconnected 0 i.succ).some).symm

/-- For a connected graph with strictly positive edge weights, `reducedLaplacian a` is invertible.
-/
theorem isUnit_reducedLaplacian_of_connected {p : ℕ} (G : SimpleGraph (Fin (p + 1)))
    (hG : G.Connected) {a : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (ha : a.IsSymm)
    (ha_nonneg : ∀ u v, 0 ≤ a u v) (ha_pos : ∀ u v, G.Adj u v → 0 < a u v) :
    IsUnit (reducedLaplacian a) :=
  (posDef_reducedLaplacian_of_connected G hG ha ha_nonneg ha_pos).isUnit

/-- Conservation law balance equation `X - B *ᵥ Y = 0` relating node injections `X` and node
potentials `Y` under a Laplacian operator `B`. -/
def SatisfiesConservationLaw {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (X Y : Fin n → ℝ) : Prop :=
  X - B *ᵥ Y = 0

/-- Definitional characterization of `SatisfiesConservationLaw`. -/
theorem satisfiesConservationLaw_def {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (X Y : Fin n → ℝ) :
    SatisfiesConservationLaw B X Y ↔ X - B *ᵥ Y = 0 := by
  rfl

@[simp, grind =]
theorem satisfiesConservationLaw_iff {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} {X Y : Fin n → ℝ} :
    SatisfiesConservationLaw B X Y ↔ X - B *ᵥ Y = 0 := by
  rfl

/-- Total flow conservation on the unreduced network: whenever `a` is symmetric and
`SatisfiesConservationLaw (unreducedLaplacian a) X Y` holds, the node injections sum to zero
(`∑ i, X i = 0`). -/
theorem sum_eq_zero_of_satisfiesConservationLaw_unreduced {p : ℕ}
    {a : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (ha : a.IsSymm)
    {X Y : Fin (p + 1) → ℝ} (hcons : SatisfiesConservationLaw (unreducedLaplacian a) X Y) :
    ∑ i : Fin (p + 1), X i = 0 := by
  have hXY : X = unreducedLaplacian a *ᵥ Y := sub_eq_zero.mp hcons
  have hones : (fun _ : Fin (p + 1) ↦ (1 : ℝ)) ⬝ᵥ X = ∑ i : Fin (p + 1), X i := by
    simp [dotProduct]
  rw [← hones, hXY, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, (isSymm_unreducedLaplacian ha).eq,
    unreducedLaplacian_mulVec_ones, zero_dotProduct]

/-- When `B` is positive definite, `X - B *ᵥ Y = 0` uniquely determines `Y = B⁻¹ *ᵥ X`. -/
theorem eq_inv_mulVec_of_satisfiesConservationLaw {p : ℕ}
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosDef) {X Y : Fin p → ℝ}
    (hcons : SatisfiesConservationLaw B X Y) :
    Y = B⁻¹ *ᵥ X := by
  have hXY : B *ᵥ Y = X := (sub_eq_zero.mp hcons).symm
  have hBdet : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
  rw [← hXY, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hBdet, Matrix.one_mulVec]

end GraphLaplacian

end Papers.arxiv_2302_00002
