module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natasha Rozhkovskaya, "Lattice aggregations of boxes and symmetric functions", arXiv:2312.03168
(v1), https://arxiv.org/abs/2312.03168. Original paper copyright (c) 2023 Natasha Rozhkovskaya,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Elementary Symmetric Functions, Box-Cutting Polynomials, and the Euler Operator

This module formalizes Section 4.2 ("Elementary symmetric functions") together with the
Euler differential-operator and Stirling-number polynomial identities used in Sections 4.3 and 5.1
of Natasha Rozhkovskaya, *"Lattice aggregations of boxes and symmetric functions"*,
`arXiv:2312.03168v1`.

## Main declarations

* `Papers.arxiv_2312_03168.elemSymm`: evaluation `E_k(a_1, …, a_n)` of the `k`-th elementary
  symmetric
  polynomial at `a : Fin n → ℝ`, built directly on `MvPolynomial.esymm`.
* `Papers.arxiv_2312_03168.prod_sub_eq_sum_elemSymm`: Vieta root expansion
  `∏ j, (u - a j) = ∑ k ∈ range (n + 1), (-1) ^ (n - k) * elemSymm (n - k) a * u ^ k`.
* `Papers.arxiv_2312_03168.boxPieceVol`, `Papers.arxiv_2312_03168.boxSliceSum`: mixed box
  volumes `r_I(a, b)` and
  their `k`-direction slice sums `R_k(a, b)`.
* `Papers.arxiv_2312_03168.boxGenPoly`, `Papers.arxiv_2312_03168.boxGenPolyPos`: the full
  generating polynomial
  `∑_{k=0}^l u^k R_k(a, b)` and positive-index sum `∑_{k=1}^l u^k R_k(a, b)`.
* `Papers.arxiv_2312_03168.boxGenPoly_eq_prod`,
  `Papers.arxiv_2312_03168.boxGenPolyPos_eq_prod_sub`: factorization
  `∑_{k=0}^l u^k R_k(a, b) = ∏ i, (a_i + u b_i)` and the corresponding identity for the `k ≥ 1`
  sum.
* `Papers.arxiv_2312_03168.boxSliceSum_eq_prod_right_mul_elemSymm`,
  `Papers.arxiv_2312_03168.boxSliceSum_eq_prod_left_mul_elemSymm`: expressions of `R_k(a, b)` via
  elementary
  symmetric polynomials of coordinate ratios when the denominators are nonzero.
* `Papers.arxiv_2312_03168.eulerDerivOp`: the Euler differential operator `u ∂_u` on `ℝ → ℝ`,
  together with
  its iterated action `eulerDerivOp_iter_sum_pow`, `eulerDerivOp_iter_boxGenPoly`,
  `eulerDerivOp_iter_boxGenPolyPos`, the Stirling-number expansion
  `eulerDerivOp_iter_boxGenPolyPos_eq_stirlingSecond`, and Macdonald's logarithmic product
  derivative identity `eulerDerivOp_prod_one_add_div`.

## Source correspondence

* Section 4.2, Definition 4.1 and equation (line 515): `elemSymm`, `prod_sub_eq_sum_elemSymm`.
* Section 4.2, Lemma 4.2 (`\label{MC-1}`, lines 518–563): `boxPieceVol`, `boxSliceSum`,
  `boxGenPoly`, `boxGenPolyPos`, `boxGenPoly_eq_prod`, `boxGenPolyPos_eq_prod_sub`,
  `boxSliceSum_eq_prod_right_mul_elemSymm`, `boxSliceSum_eq_prod_left_mul_elemSymm`.
* Section 4.3, proof of Proposition 4.4 (`\label{moments}`, lines 618–628): `eulerDerivOp`,
  `eulerDerivOp_iter_boxGenPolyPos`, `eulerDerivOp_iter_boxGenPolyPos_eq_stirlingSecond`.
* Section 5.1, proof of Proposition 5.1 (`\label{MC-2}`, lines 699–702):
  `eulerDerivOp_prod_one_add_div`.

## Formalization Notes

In Lemma 4.2 of `arXiv:2312.03168v1`:
1. Line 525 defines `\mathcal{R}(a, b)[u] = ∑_{k=1}^l u^k R_k(a, b)` starting at `k = 1`, whereas
   Lemma 4.2(1) (line 533) states `\mathcal{R}(a, b)[u] = ∏_{i=1}^l (a_i + u b_i)` and its proof
   (line 548) sums from `k = 0` to `l`. The `k = 0` term equals `R_0(a, b) = ∏_{i=1}^l a_i`, which
   is nonzero whenever all `a_i ≠ 0` (`boxGenPolyPos_ne_prod_counterexample`); both the `k ≥ 0`
   polynomial `boxGenPoly` and the `k ≥ 1` polynomial `boxGenPolyPos` are formalized, and
   `boxGenPolyPos_sub_eq_boxGenPoly_sub` shows that the `k = 0` term cancels in the differences
   used in Section 4.3.
2. Lemma 4.2(2) (line 537) writes `R_k(a, b) = b_1 ⋯ b_l E_{l-k}(a_1/b_1, …, a_l/b_l) =
   a_1 ⋯ a_l E_k(b_1/a_1, …, b_l/a_l)` for `a, b ∈ ℝ^l` without requiring `b_i ≠ 0` or `a_i ≠ 0`.
   When a coordinate of `b` (respectively `a`) vanishes, the prefactor `∏_i b_i` (respectively
   `∏_i a_i`) vanishes for every choice of quotient tuple whereas `R_k(a, b)` can be nonzero
   (`boxSliceSum_right_zero_counterexample`, `boxSliceSum_left_zero_counterexample`). The repaired
   identities include explicit nonzero-coordinate hypotheses (`hb : ∀ i, b i ≠ 0` and
   `ha : ∀ i, a i ≠ 0`) as well as `hk : k ≤ l` for `l - k`.
-/

public section

namespace Papers.arxiv_2312_03168

/-! ### Elementary symmetric polynomials on `Fin n → ℝ` -/

section ElemSymm

/-- Evaluation of the `k`-th elementary symmetric polynomial at a tuple `a : Fin n → ℝ`. -/
noncomputable def elemSymm {n : ℕ} (k : ℕ) (a : Fin n → ℝ) : ℝ :=
  MvPolynomial.eval a (MvPolynomial.esymm (Fin n) ℝ k)

/-- Unfolding equation for `elemSymm` in terms of `MvPolynomial.esymm`. -/
theorem elemSymm_def {n : ℕ} (k : ℕ) (a : Fin n → ℝ) :
    elemSymm k a = MvPolynomial.eval a (MvPolynomial.esymm (Fin n) ℝ k) := by
  rfl

@[simp, grind =]
theorem elemSymm_zero {n : ℕ} (a : Fin n → ℝ) : elemSymm 0 a = 1 := by
  simp [elemSymm]

/-- Explicit monomial-sum expansion of `elemSymm k a` over `k`-element subsets of `Fin n`. -/
theorem elemSymm_eq_sum_powersetCard {n : ℕ} (k : ℕ) (a : Fin n → ℝ) :
    elemSymm k a = ∑ I ∈ Finset.powersetCard k Finset.univ, ∏ i ∈ I, a i := by
  simp [elemSymm, MvPolynomial.esymm]

/-- Agreement of `elemSymm k a` with `Multiset.esymm` on the multiset of coordinates of `a`. -/
theorem elemSymm_eq_multiset_esymm {n : ℕ} (k : ℕ) (a : Fin n → ℝ) :
    elemSymm k a = (Finset.univ.val.map a).esymm k := by
  rw [elemSymm_eq_sum_powersetCard, Finset.esymm_map_val]

/-- The `k`-th elementary symmetric polynomial in `n` variables vanishes when `n < k`. -/
theorem elemSymm_eq_zero_of_lt {n k : ℕ} (h : n < k) (a : Fin n → ℝ) : elemSymm k a = 0 := by
  rw [elemSymm_eq_multiset_esymm]
  exact Multiset.esymm_of_card_lt (by simpa using h)

@[simp, grind =]
theorem elemSymm_one {n : ℕ} (a : Fin n → ℝ) : elemSymm 1 a = ∑ i, a i := by
  simp [elemSymm]

/-- The top elementary symmetric polynomial `elemSymm n a` is the product of all coordinates. -/
theorem elemSymm_self {n : ℕ} (a : Fin n → ℝ) : elemSymm n a = ∏ i, a i := by
  rw [elemSymm_eq_sum_powersetCard]
  have hpow : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} :=
    (congrArg (fun m ↦ Finset.powersetCard m (Finset.univ : Finset (Fin n)))
      (Finset.card_fin n).symm).trans (Finset.powersetCard_self _)
  rw [hpow, Finset.sum_singleton]

/-- Homogeneity of degree `k` of `elemSymm k` under uniform scalar multiplication of coordinates. -/
theorem elemSymm_smul {n : ℕ} (c : ℝ) (k : ℕ) (a : Fin n → ℝ) :
    elemSymm k (fun i ↦ c * a i) = c ^ k * elemSymm k a := by
  rw [elemSymm_eq_sum_powersetCard, elemSymm_eq_sum_powersetCard, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hI).2]

/-- Permutation invariance of `elemSymm k` under `Equiv.Perm (Fin n)`. -/
theorem elemSymm_comp_equiv {n : ℕ} (k : ℕ) (a : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    elemSymm k (a ∘ σ) = elemSymm k a := by
  rw [elemSymm_def, elemSymm_def, ← MvPolynomial.eval_rename, MvPolynomial.esymm_isSymmetric]

/-- Expansion of the monic polynomial `∏ j, (u - a j)` with roots `a_0, …, a_{n-1}` in terms of
elementary symmetric polynomials. -/
theorem prod_sub_eq_sum_elemSymm {n : ℕ} (a : Fin n → ℝ) (u : ℝ) :
    (∏ j : Fin n, (u - a j)) =
      ∑ k ∈ Finset.range (n + 1), (-1) ^ (n - k) * elemSymm (n - k) a * u ^ k := by
  rw [Finset.prod_sub (fun _ : Fin n ↦ u) a Finset.univ, Finset.powerset_card_biUnion,
    Finset.sum_biUnion]
  · rw [Finset.card_fin, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Nat.add_sub_cancel]
    rw [elemSymm_eq_sum_powersetCard]
    have hmul :
        (-1) ^ (n - k) * (∑ I ∈ Finset.powersetCard (n - k) Finset.univ, ∏ i ∈ I, a i) * u ^ k =
          ∑ I ∈ Finset.powersetCard (n - k) Finset.univ,
            ((-1) ^ (n - k) * u ^ k) * ∏ i ∈ I, a i := by
      rw [mul_right_comm, ← Finset.mul_sum]
    rw [hmul]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    have hcard := (Finset.mem_powersetCard.mp hI).2
    have hsdiff : (Finset.univ \ I).card = k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_fin, hcard,
        Nat.sub_sub_self hle]
    rw [hcard, Finset.prod_const, hsdiff]
  · intro x _ y _ hxy
    exact Finset.disjoint_left.mpr fun I hIx hIy ↦
      hxy ((Finset.mem_powersetCard.mp hIx).2.symm.trans (Finset.mem_powersetCard.mp hIy).2)

end ElemSymm

/-! ### Box-cutting symmetric sums and generating polynomials -/

section BoxSums

/-- Volume `(∏ j ∉ I, a j) * (∏ j ∈ I, b j)` of the sub-box taking edge lengths `b j` in
coordinate directions `I ⊆ Fin l` and `a j` in the complementary directions. -/
def boxPieceVol {l : ℕ} (I : Finset (Fin l)) (a b : Fin l → ℝ) : ℝ :=
  (∏ j ∈ Finset.univ \ I, a j) * (∏ j ∈ I, b j)

/-- Unfolding equation for `boxPieceVol`. -/
theorem boxPieceVol_def {l : ℕ} (I : Finset (Fin l)) (a b : Fin l → ℝ) :
    boxPieceVol I a b = (∏ j ∈ Finset.univ \ I, a j) * (∏ j ∈ I, b j) := by
  rfl

@[simp, grind =]
theorem boxPieceVol_empty {l : ℕ} (a b : Fin l → ℝ) : boxPieceVol ∅ a b = ∏ i, a i := by
  simp [boxPieceVol]

@[simp, grind =]
theorem boxPieceVol_univ {l : ℕ} (a b : Fin l → ℝ) : boxPieceVol Finset.univ a b = ∏ i, b i := by
  simp [boxPieceVol]

@[simp, grind =]
theorem boxPieceVol_ones_right {l : ℕ} (I : Finset (Fin l)) (a : Fin l → ℝ) :
    boxPieceVol I a (fun _ ↦ 1) = ∏ j ∈ Finset.univ \ I, a j := by
  simp [boxPieceVol]

/-- If `I` is nonempty, setting `b = 0` annihilates `boxPieceVol I a b`. -/
theorem boxPieceVol_zeros_right {l : ℕ} {I : Finset (Fin l)} (hI : I.Nonempty) (a : Fin l → ℝ) :
    boxPieceVol I a (fun _ ↦ 0) = 0 := by
  rcases hI with ⟨i, hi⟩
  simp [boxPieceVol, Finset.prod_eq_zero hi]

/-- Scaling `b` by `u` scales `boxPieceVol I a b` by `u ^ I.card`. -/
theorem boxPieceVol_mul_right {l : ℕ} (I : Finset (Fin l)) (a b : Fin l → ℝ) (u : ℝ) :
    u ^ I.card * boxPieceVol I a b = boxPieceVol I a (fun i ↦ u * b i) := by
  rw [boxPieceVol_def, boxPieceVol_def, Finset.prod_mul_distrib, Finset.prod_const]
  ring

/-- Sum `R_k(a, b)` of mixed sub-box volumes `boxPieceVol I a b` over all `k`-element subsets
`I ⊆ Fin l`. -/
def boxSliceSum {l : ℕ} (k : ℕ) (a b : Fin l → ℝ) : ℝ :=
  ∑ I ∈ Finset.powersetCard k Finset.univ, boxPieceVol I a b

/-- Unfolding equation for `boxSliceSum`. -/
theorem boxSliceSum_def {l : ℕ} (k : ℕ) (a b : Fin l → ℝ) :
    boxSliceSum k a b = ∑ I ∈ Finset.powersetCard k Finset.univ, boxPieceVol I a b := by
  rfl

@[simp, grind =]
theorem boxSliceSum_zero {l : ℕ} (a b : Fin l → ℝ) : boxSliceSum 0 a b = ∏ i, a i := by
  simp [boxSliceSum]

/-- At `k = l`, `boxSliceSum l a b` equals the product of all coordinates of `b`. -/
theorem boxSliceSum_self {l : ℕ} (a b : Fin l → ℝ) : boxSliceSum l a b = ∏ i, b i := by
  rw [boxSliceSum_def]
  have hpow : Finset.powersetCard l (Finset.univ : Finset (Fin l)) = {Finset.univ} :=
    (congrArg (fun m ↦ Finset.powersetCard m (Finset.univ : Finset (Fin l)))
      (Finset.card_fin l).symm).trans (Finset.powersetCard_self _)
  rw [hpow, Finset.sum_singleton, boxPieceVol_univ]

/-- For `l < k`, there are no `k`-element subsets of `Fin l`, so `boxSliceSum k a b = 0`. -/
theorem boxSliceSum_eq_zero_of_lt {l k : ℕ} (hk : l < k) (a b : Fin l → ℝ) :
    boxSliceSum k a b = 0 := by
  rw [boxSliceSum_def, Finset.powersetCard_eq_empty.mpr (by simpa using hk), Finset.sum_empty]

/-- Scaling `b` by `u` scales `boxSliceSum k a b` by `u ^ k`. -/
theorem boxSliceSum_mul_right {l : ℕ} (k : ℕ) (a b : Fin l → ℝ) (u : ℝ) :
    u ^ k * boxSliceSum k a b = boxSliceSum k a (fun i ↦ u * b i) := by
  rw [boxSliceSum_def, boxSliceSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  rw [← (Finset.mem_powersetCard.mp hI).2, boxPieceVol_mul_right]

/-- Specializing `b = 1` identifies `boxSliceSum k a 1` with `elemSymm (l - k) a` when `k ≤ l`. -/
theorem boxSliceSum_ones_right {l k : ℕ} (hk : k ≤ l) (a : Fin l → ℝ) :
    boxSliceSum k a (fun _ ↦ 1) = elemSymm (l - k) a := by
  rw [boxSliceSum_def, elemSymm_eq_sum_powersetCard]
  refine Finset.sum_bij' (fun I _ ↦ Finset.univ \ I) (fun J _ ↦ Finset.univ \ J) ?_ ?_ ?_ ?_ ?_
  · intro I hI
    rw [Finset.mem_powersetCard] at hI ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_sdiff_of_subset hI.1, Finset.card_fin, hI.2]
  · intro J hJ
    rw [Finset.mem_powersetCard] at hJ ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_sdiff_of_subset hJ.1, Finset.card_fin, hJ.2, Nat.sub_sub_self hk]
  · intro I _
    ext x
    simp
  · intro J _
    ext x
    simp
  · intro I _
    simp [boxPieceVol]

/-- Specializing `b = 0` annihilates `boxSliceSum k a 0` for every positive index `1 ≤ k`. -/
theorem boxSliceSum_zeros_right {l k : ℕ} (hk : 1 ≤ k) (a : Fin l → ℝ) :
    boxSliceSum k a (fun _ ↦ 0) = 0 := by
  rw [boxSliceSum_def]
  refine Finset.sum_eq_zero fun I hI ↦ boxPieceVol_zeros_right ?_ a
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  have hcard := (Finset.mem_powersetCard.mp hI).2
  simp at hcard
  omega

/-- Full box-cutting generating polynomial `∑ k ∈ range (l + 1), u ^ k * boxSliceSum k a b`,
including the `k = 0` term `∏ i, a i`. -/
def boxGenPoly {l : ℕ} (a b : Fin l → ℝ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (l + 1), u ^ k * boxSliceSum k a b

/-- Unfolding equation for `boxGenPoly`. -/
theorem boxGenPoly_def {l : ℕ} (a b : Fin l → ℝ) (u : ℝ) :
    boxGenPoly a b u = ∑ k ∈ Finset.range (l + 1), u ^ k * boxSliceSum k a b := by
  rfl

/-- Positive-index box-cutting polynomial `∑ k ∈ Icc 1 l, u ^ k * boxSliceSum k a b`, summing over
directions `1 ≤ k ≤ l`. -/
def boxGenPolyPos {l : ℕ} (a b : Fin l → ℝ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 l, u ^ k * boxSliceSum k a b

/-- Unfolding equation for `boxGenPolyPos`. -/
theorem boxGenPolyPos_def {l : ℕ} (a b : Fin l → ℝ) (u : ℝ) :
    boxGenPolyPos a b u = ∑ k ∈ Finset.Icc 1 l, u ^ k * boxSliceSum k a b := by
  rfl

/-- Decomposition of `boxGenPoly` into its `k = 0` constant term `∏ i, a i` plus `boxGenPolyPos`. -/
theorem boxGenPoly_eq_prod_add_pos {l : ℕ} (a b : Fin l → ℝ) (u : ℝ) :
    boxGenPoly a b u = (∏ i, a i) + boxGenPolyPos a b u := by
  have hrange : Finset.range (l + 1) = insert 0 (Finset.Icc 1 l) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [boxGenPoly_def, boxGenPolyPos_def, hrange, Finset.sum_insert (by simp)]
  simp

/-- Because `boxGenPoly a b u` and `boxGenPoly a c u` share the `k = 0` term `∏ i, a i`, their
difference agrees with the difference of `boxGenPolyPos`. -/
theorem boxGenPolyPos_sub_eq_boxGenPoly_sub {l : ℕ} (a b c : Fin l → ℝ) (u : ℝ) :
    boxGenPolyPos a b u - boxGenPolyPos a c u = boxGenPoly a b u - boxGenPoly a c u := by
  rw [boxGenPoly_eq_prod_add_pos a b u, boxGenPoly_eq_prod_add_pos a c u]
  ring

/-- Factorization of the full generating polynomial into linear edge factors:
`∑_{k=0}^l u^k R_k(a, b) = ∏_{i=1}^l (a_i + u b_i)`. -/
theorem boxGenPoly_eq_prod {l : ℕ} (a b : Fin l → ℝ) (u : ℝ) :
    boxGenPoly a b u = ∏ i, (a i + u * b i) := by
  have hcomm : (∏ i : Fin l, (a i + u * b i)) =
      ∏ i ∈ (Finset.univ : Finset (Fin l)), (u * b i + a i) :=
    Finset.prod_congr rfl fun _ _ ↦ add_comm _ _
  rw [hcomm, Finset.prod_add, Finset.powerset_card_biUnion, Finset.sum_biUnion]
  · rw [Finset.card_fin, boxGenPoly_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [boxSliceSum_mul_right, boxSliceSum_def]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [boxPieceVol_def, mul_comm]
  · intro x _ y _ hxy
    exact Finset.disjoint_left.mpr fun I hIx hIy ↦
      hxy ((Finset.mem_powersetCard.mp hIx).2.symm.trans (Finset.mem_powersetCard.mp hIy).2)

/-- Product formula for the positive-index generating polynomial `boxGenPolyPos`, subtracting the
`k = 0` term `∏ i, a i`. -/
theorem boxGenPolyPos_eq_prod_sub {l : ℕ} (a b : Fin l → ℝ) (u : ℝ) :
    boxGenPolyPos a b u = (∏ i, (a i + u * b i)) - ∏ i, a i := by
  linarith [boxGenPoly_eq_prod_add_pos a b u, boxGenPoly_eq_prod a b u]

/-- When `a` has nonzero coordinates, `boxGenPoly a b u` factors out `∏ i, a i` times
`∏ i, (1 + u * b i / a i)`. -/
theorem boxGenPoly_eq_prod_left_mul_prod_one_add {l : ℕ} {a : Fin l → ℝ} (ha : ∀ i, a i ≠ 0)
    (b : Fin l → ℝ) (u : ℝ) :
    boxGenPoly a b u = (∏ i, a i) * ∏ i, (1 + u * b i / a i) := by
  rw [boxGenPoly_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hai := ha i
  field_simp

/-- Counterexample showing that the `k ≥ 1` sum `boxGenPolyPos a b u` differs from
`∏ i, (a i + u * b i)` at `l = 2`, `a = b = (1, 1)`, `u = 1` (`3 ≠ 4`), because the `k = 0` term
`∏ i, a i = 1` is omitted. -/
theorem boxGenPolyPos_ne_prod_counterexample :
    let a : Fin 2 → ℝ := ![1, 1]
    let b : Fin 2 → ℝ := ![1, 1]
    boxGenPolyPos a b 1 ≠ ∏ i, (a i + 1 * b i) := by
  intro a b h
  have hsub := boxGenPolyPos_eq_prod_sub a b 1
  rw [h, Fin.prod_univ_two, Fin.prod_univ_two] at hsub
  norm_num [a, b] at hsub

/-- Expression of `boxSliceSum k a b` in terms of `∏ i, b i` and the `(l - k)`-th elementary
symmetric polynomial of `a i / b i` when `k ≤ l` and every `b i ≠ 0`. -/
theorem boxSliceSum_eq_prod_right_mul_elemSymm {l k : ℕ} (hk : k ≤ l) {a b : Fin l → ℝ}
    (hb : ∀ i, b i ≠ 0) :
    boxSliceSum k a b = (∏ i, b i) * elemSymm (l - k) (fun i ↦ a i / b i) := by
  rw [← boxSliceSum_ones_right hk (fun i ↦ a i / b i), boxSliceSum_def, boxSliceSum_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [boxPieceVol_ones_right, boxPieceVol_def, ← Finset.prod_sdiff (Finset.subset_univ I)]
  have hcancel :
      (∏ j ∈ Finset.univ \ I, b j) * (∏ j ∈ Finset.univ \ I, (a j / b j)) =
        ∏ j ∈ Finset.univ \ I, a j := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ mul_div_cancel₀ (a j) (hb j)
  calc
    boxPieceVol I a b = (∏ j ∈ Finset.univ \ I, a j) * ∏ j ∈ I, b j := rfl
    _ = ((∏ j ∈ Finset.univ \ I, b j) * ∏ j ∈ Finset.univ \ I, (a j / b j)) * ∏ j ∈ I, b j := by
      rw [hcancel]
    _ = ((∏ j ∈ Finset.univ \ I, b j) * ∏ j ∈ I, b j) * ∏ j ∈ Finset.univ \ I, (a j / b j) := by
      ring

/-- Expression of `boxSliceSum k a b` in terms of `∏ i, a i` and the `k`-th elementary symmetric
polynomial of `b i / a i` when every `a i ≠ 0`. -/
theorem boxSliceSum_eq_prod_left_mul_elemSymm {l : ℕ} (k : ℕ) {a b : Fin l → ℝ}
    (ha : ∀ i, a i ≠ 0) :
    boxSliceSum k a b = (∏ i, a i) * elemSymm k (fun i ↦ b i / a i) := by
  rw [boxSliceSum_def, elemSymm_eq_sum_powersetCard, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [boxPieceVol_def, ← Finset.prod_sdiff (Finset.subset_univ I)]
  have hcancel :
      (∏ j ∈ I, a j) * (∏ j ∈ I, (b j / a j)) = ∏ j ∈ I, b j := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ mul_div_cancel₀ (b j) (ha j)
  calc
    (∏ j ∈ Finset.univ \ I, a j) * ∏ j ∈ I, b j =
        (∏ j ∈ Finset.univ \ I, a j) * ((∏ j ∈ I, a j) * ∏ j ∈ I, (b j / a j)) := by
      rw [hcancel]
    _ = ((∏ j ∈ Finset.univ \ I, a j) * ∏ j ∈ I, a j) * ∏ j ∈ I, (b j / a j) := by ring

/-- Division-free counterexample showing that when some `b i = 0` (`a = (1, 1)`, `b = (1, 0)`),
no choice of quotient tuple `q : Fin 2 → ℝ` satisfies `(∏ i, b i) * elemSymm (2 - 1) q =
boxSliceSum 1 a b`, since `∏ i, b i = 0` whereas `boxSliceSum 1 a b = 1`. -/
theorem boxSliceSum_right_zero_counterexample :
    let a : Fin 2 → ℝ := ![1, 1]
    let b : Fin 2 → ℝ := ![1, 0]
    ∀ q : Fin 2 → ℝ, (∏ i, b i) * elemSymm (2 - 1) q ≠ boxSliceSum 1 a b := by
  intro a b q h
  have hgen := boxGenPoly_eq_prod a b 1
  rw [boxGenPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    boxSliceSum_zero, boxSliceSum_self, Fin.prod_univ_two, Fin.prod_univ_two,
    Fin.prod_univ_two] at hgen
  have hb0 : ∏ i : Fin 2, b i = 0 := by
    rw [Fin.prod_univ_two]
    norm_num [b]
  rw [hb0, zero_mul] at h
  norm_num [a, b, ← h] at hgen

/-- Division-free counterexample showing that when some `a i = 0` (`a = (1, 0)`, `b = (1, 1)`),
no choice of quotient tuple `q : Fin 2 → ℝ` satisfies `(∏ i, a i) * elemSymm 1 q =
boxSliceSum 1 a b`, since `∏ i, a i = 0` whereas `boxSliceSum 1 a b = 1`. -/
theorem boxSliceSum_left_zero_counterexample :
    let a : Fin 2 → ℝ := ![1, 0]
    let b : Fin 2 → ℝ := ![1, 1]
    ∀ q : Fin 2 → ℝ, (∏ i, a i) * elemSymm 1 q ≠ boxSliceSum 1 a b := by
  intro a b q h
  have hgen := boxGenPoly_eq_prod a b 1
  rw [boxGenPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    boxSliceSum_zero, boxSliceSum_self, Fin.prod_univ_two, Fin.prod_univ_two,
    Fin.prod_univ_two] at hgen
  have ha0 : ∏ i : Fin 2, a i = 0 := by
    rw [Fin.prod_univ_two]
    norm_num [a]
  rw [ha0, zero_mul] at h
  norm_num [a, b, ← h] at hgen

end BoxSums

/-! ### The Euler differential operator `u ∂_u`, Stirling numbers, and product derivatives -/

section EulerDerivOp

/-- The Euler differential operator `u ∂_u` acting on functions `f : ℝ → ℝ` via
`eulerDerivOp f u = u * deriv f u`. -/
noncomputable def eulerDerivOp (f : ℝ → ℝ) : ℝ → ℝ :=
  fun u ↦ u * deriv f u

/-- Unfolding equation for `eulerDerivOp`. -/
theorem eulerDerivOp_def (f : ℝ → ℝ) : eulerDerivOp f = fun u ↦ u * deriv f u := by
  rfl

@[simp, grind =]
theorem eulerDerivOp_apply (f : ℝ → ℝ) (u : ℝ) : eulerDerivOp f u = u * deriv f u := by
  rfl

@[simp]
theorem eulerDerivOp_const (c : ℝ) : eulerDerivOp (fun _ ↦ c) = fun _ ↦ 0 := by
  ext u
  simp [eulerDerivOp]

@[simp]
theorem eulerDerivOp_add_const (f : ℝ → ℝ) (c : ℝ) :
    eulerDerivOp (fun v ↦ f v + c) = eulerDerivOp f := by
  ext u
  simp [eulerDerivOp]

@[simp]
theorem eulerDerivOp_sub_const (f : ℝ → ℝ) (c : ℝ) :
    eulerDerivOp (fun v ↦ f v - c) = eulerDerivOp f := by
  ext u
  simp [eulerDerivOp]

private lemma eulerDerivOp_const_mul_fun (c : ℝ) (f : ℝ → ℝ) :
    eulerDerivOp (fun v ↦ c * f v) = fun u ↦ c * eulerDerivOp f u := by
  ext u
  rw [eulerDerivOp_apply, eulerDerivOp_apply, deriv_const_mul_field]
  ring

/-- Constant factors commute with arbitrary iterates `eulerDerivOp^[p]`. -/
theorem eulerDerivOp_iter_const_mul (p : ℕ) (c : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    (eulerDerivOp^[p]) (fun v ↦ c * f v) u = c * (eulerDerivOp^[p]) f u := by
  induction p generalizing f u with
  | zero => rfl
  | succ p ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, eulerDerivOp_const_mul_fun, ih]

private lemma pow_mul_descFactorial_pow_sub (k r : ℕ) (u : ℝ) :
    u ^ r * ((k.descFactorial r : ℝ) * u ^ (k - r)) = (k.descFactorial r : ℝ) * u ^ k := by
  rcases le_or_gt r k with hrk | hkr
  · calc
      u ^ r * ((k.descFactorial r : ℝ) * u ^ (k - r)) =
          (k.descFactorial r : ℝ) * (u ^ r * u ^ (k - r)) := by ring
      _ = (k.descFactorial r : ℝ) * u ^ k := by rw [← pow_add, Nat.add_sub_of_le hrk]
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hkr]

private lemma eulerDerivOp_pow (k : ℕ) :
    eulerDerivOp (fun v : ℝ ↦ v ^ k) = fun u ↦ (k : ℝ) * u ^ k := by
  ext u
  have h1 := pow_mul_descFactorial_pow_sub k 1 u
  rw [pow_one, Nat.descFactorial_one] at h1
  rw [eulerDerivOp_apply, ← iteratedDeriv_one, iteratedDeriv_pow, Nat.descFactorial_one, h1]

private lemma eulerDerivOp_sum_pow_fun (s : Finset ℕ) (c : ℕ → ℝ) :
    eulerDerivOp (fun v ↦ ∑ k ∈ s, c k * v ^ k) = fun u ↦ ∑ k ∈ s, (c k * (k : ℝ)) * u ^ k := by
  ext u
  rw [eulerDerivOp_apply, deriv_fun_sum (fun k _ ↦ by fun_prop), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := congrFun (eulerDerivOp_pow k) u
  rw [eulerDerivOp_apply] at hk
  rw [deriv_const_mul_field]
  calc
    u * (c k * deriv (fun v ↦ v ^ k) u) = c k * (u * deriv (fun v ↦ v ^ k) u) := by ring
    _ = c k * ((k : ℝ) * u ^ k) := by rw [hk]
    _ = c k * (k : ℝ) * u ^ k := by ring

/-- Action of the iterated Euler operator `(u ∂_u)^p` on a finite linear combination of monomials
`∑ k ∈ s, c k * v ^ k`, multiplying the `k`-th coefficient by `k ^ p`. -/
theorem eulerDerivOp_iter_sum_pow (p : ℕ) (s : Finset ℕ) (c : ℕ → ℝ) (u : ℝ) :
    (eulerDerivOp^[p]) (fun v ↦ ∑ k ∈ s, c k * v ^ k) u =
      ∑ k ∈ s, c k * (k : ℝ) ^ p * u ^ k := by
  suffices hfun : ∀ c : ℕ → ℝ,
      (eulerDerivOp^[p]) (fun v ↦ ∑ k ∈ s, c k * v ^ k) =
        fun u ↦ ∑ k ∈ s, c k * (k : ℝ) ^ p * u ^ k from
    congrFun (hfun c) u
  induction p with
  | zero =>
    intro c
    ext v
    simp
  | succ p ih =>
    intro c
    rw [Function.iterate_succ_apply, eulerDerivOp_sum_pow_fun, ih]
    ext v
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ']
    ring

/-- Companion form of `eulerDerivOp_iter_sum_pow` with monomials written as `v ^ k * c k`. -/
theorem eulerDerivOp_iter_sum_pow_mul (p : ℕ) (s : Finset ℕ) (c : ℕ → ℝ) (u : ℝ) :
    (eulerDerivOp^[p]) (fun v ↦ ∑ k ∈ s, v ^ k * c k) u =
      ∑ k ∈ s, (k : ℝ) ^ p * u ^ k * c k := by
  have hcomm : (fun v ↦ ∑ k ∈ s, v ^ k * c k) = fun v ↦ ∑ k ∈ s, c k * v ^ k := by
    ext v
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm, eulerDerivOp_iter_sum_pow]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Action of `(u ∂_u)^p` on the full generating polynomial `boxGenPoly a b`. -/
theorem eulerDerivOp_iter_boxGenPoly {l : ℕ} (p : ℕ) (a b : Fin l → ℝ) (u : ℝ) :
    (eulerDerivOp^[p]) (boxGenPoly a b) u =
      ∑ k ∈ Finset.range (l + 1), (k : ℝ) ^ p * u ^ k * boxSliceSum k a b :=
  eulerDerivOp_iter_sum_pow_mul p (Finset.range (l + 1)) (fun k ↦ boxSliceSum k a b) u

/-- Action of `(u ∂_u)^p` on the positive-index generating polynomial `boxGenPolyPos a b`. -/
theorem eulerDerivOp_iter_boxGenPolyPos {l : ℕ} (p : ℕ) (a b : Fin l → ℝ) (u : ℝ) :
    (eulerDerivOp^[p]) (boxGenPolyPos a b) u =
      ∑ k ∈ Finset.Icc 1 l, (k : ℝ) ^ p * u ^ k * boxSliceSum k a b :=
  eulerDerivOp_iter_sum_pow_mul p (Finset.Icc 1 l) (fun k ↦ boxSliceSum k a b) u

/-- Linearity of `eulerDerivOp^[p]` on differences `boxGenPoly a b - boxGenPoly a c`. -/
theorem eulerDerivOp_iter_boxGenPoly_sub {l : ℕ} (p : ℕ) (a b c : Fin l → ℝ) (u : ℝ) :
    (eulerDerivOp^[p]) (fun v ↦ boxGenPoly a b v - boxGenPoly a c v) u =
      (eulerDerivOp^[p]) (boxGenPoly a b) u - (eulerDerivOp^[p]) (boxGenPoly a c) u := by
  have hdiff : (fun v ↦ boxGenPoly a b v - boxGenPoly a c v) =
      fun v ↦ ∑ k ∈ Finset.range (l + 1), (boxSliceSum k a b - boxSliceSum k a c) * v ^ k := by
    ext v
    rw [boxGenPoly_def, boxGenPoly_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdiff, eulerDerivOp_iter_sum_pow, eulerDerivOp_iter_boxGenPoly,
    eulerDerivOp_iter_boxGenPoly, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linearity of `eulerDerivOp^[p]` on differences `boxGenPolyPos a b - boxGenPolyPos a c`. -/
theorem eulerDerivOp_iter_boxGenPolyPos_sub {l : ℕ} (p : ℕ) (a b c : Fin l → ℝ) (u : ℝ) :
    (eulerDerivOp^[p]) (fun v ↦ boxGenPolyPos a b v - boxGenPolyPos a c v) u =
      (eulerDerivOp^[p]) (boxGenPolyPos a b) u - (eulerDerivOp^[p]) (boxGenPolyPos a c) u := by
  have hdiff : (fun v ↦ boxGenPolyPos a b v - boxGenPolyPos a c v) =
      fun v ↦ ∑ k ∈ Finset.Icc 1 l, (boxSliceSum k a b - boxSliceSum k a c) * v ^ k := by
    ext v
    rw [boxGenPolyPos_def, boxGenPolyPos_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdiff, eulerDerivOp_iter_sum_pow, eulerDerivOp_iter_boxGenPolyPos,
    eulerDerivOp_iter_boxGenPolyPos, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring


private lemma eulerDerivOp_iter_sum_pow_mul_eq_stirlingSecond (p : ℕ) (s : Finset ℕ) (c : ℕ → ℝ)
    (u : ℝ) :
    (eulerDerivOp^[p]) (fun v ↦ ∑ k ∈ s, v ^ k * c k) u =
      ∑ r ∈ Finset.range (p + 1),
        (Nat.stirlingSecond p r : ℝ) * u ^ r *
          iteratedDeriv r (fun v ↦ ∑ k ∈ s, v ^ k * c k) u := by
  rw [eulerDerivOp_iter_sum_pow_mul]
  have hiter : ∀ r : ℕ,
      iteratedDeriv r (fun v : ℝ ↦ ∑ k ∈ s, v ^ k * c k) u =
        ∑ k ∈ s, (k.descFactorial r : ℝ) * u ^ (k - r) * c k := by
    intro r
    rw [iteratedDeriv_fun_sum (fun k _ ↦ by fun_prop)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDeriv_mul_const_field, iteratedDeriv_pow]
  simp_rw [hiter, Finset.mul_sum]
  have hswap :
      (∑ x ∈ Finset.range (p + 1), ∑ k ∈ s,
          (Nat.stirlingSecond p x : ℝ) * u ^ x *
            ((k.descFactorial x : ℝ) * u ^ (k - x) * c k)) =
        ∑ x ∈ Finset.range (p + 1), ∑ k ∈ s,
          (Nat.stirlingSecond p x : ℝ) * (k.descFactorial x : ℝ) * u ^ k * c k := by
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    calc
      (Nat.stirlingSecond p r : ℝ) * u ^ r * ((k.descFactorial r : ℝ) * u ^ (k - r) * c k) =
          (Nat.stirlingSecond p r : ℝ) * (u ^ r * ((k.descFactorial r : ℝ) * u ^ (k - r))) * c k :=
        by ring
      _ = (Nat.stirlingSecond p r : ℝ) * (k.descFactorial r : ℝ) * u ^ k * c k := by
        rw [pow_mul_descFactorial_pow_sub]
        ring
  rw [hswap, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hstirling :
      (k : ℝ) ^ p =
        ∑ r ∈ Finset.range (p + 1), (Nat.stirlingSecond p r : ℝ) * (k.descFactorial r : ℝ) := by
    exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial k p
  rw [hstirling, Finset.sum_mul, Finset.sum_mul]

/-- Expansion of `(u ∂_u)^p` on `boxGenPolyPos a b` in terms of Stirling numbers of the second
kind `Nat.stirlingSecond p r` and `r`-th derivatives `iteratedDeriv r`:
`(u ∂_u)^p \mathcal{R}(a, b)[u] = ∑_{r=0}^p S(p, r) u^r ∂_u^r \mathcal{R}(a, b)[u]`. -/
theorem eulerDerivOp_iter_boxGenPolyPos_eq_stirlingSecond {l : ℕ} (p : ℕ) (a b : Fin l → ℝ)
    (u : ℝ) :
    (eulerDerivOp^[p]) (boxGenPolyPos a b) u =
      ∑ r ∈ Finset.range (p + 1),
        (Nat.stirlingSecond p r : ℝ) * u ^ r * iteratedDeriv r (boxGenPolyPos a b) u :=
  eulerDerivOp_iter_sum_pow_mul_eq_stirlingSecond p (Finset.Icc 1 l) (fun k ↦ boxSliceSum k a b) u

/-- Expansion of `(u ∂_u)^p` on `boxGenPoly a b` in terms of Stirling numbers of the second kind
and `r`-th iterated derivatives. -/
theorem eulerDerivOp_iter_boxGenPoly_eq_stirlingSecond {l : ℕ} (p : ℕ) (a b : Fin l → ℝ) (u : ℝ) :
    (eulerDerivOp^[p]) (boxGenPoly a b) u =
      ∑ r ∈ Finset.range (p + 1),
        (Nat.stirlingSecond p r : ℝ) * u ^ r * iteratedDeriv r (boxGenPoly a b) u :=
  eulerDerivOp_iter_sum_pow_mul_eq_stirlingSecond p (Finset.range (l + 1))
    (fun k ↦ boxSliceSum k a b) u

/-- Logarithmic product derivative identity for the Euler operator:
`u ∂_u ∏_{i=1}^l (1 + u / a_i) = (∑_{i=1}^l u / (u + a_i)) ∏_{i=1}^l (1 + u / a_i)`
whenever `a_i ≠ 0` and `u + a_i ≠ 0` for all `i`. -/
theorem eulerDerivOp_prod_one_add_div {l : ℕ} {a : Fin l → ℝ} {u : ℝ} (ha : ∀ i, a i ≠ 0)
    (hu : ∀ i, u + a i ≠ 0) :
    eulerDerivOp (fun v ↦ ∏ i, (1 + v / a i)) u =
      (∑ i, u / (u + a i)) * ∏ i, (1 + u / a i) := by
  have hderiv :
      HasDerivAt (fun v : ℝ ↦ ∏ i ∈ (Finset.univ : Finset (Fin l)), (1 + v / a i))
        (∑ i ∈ (Finset.univ : Finset (Fin l)),
          (∏ j ∈ (Finset.univ : Finset (Fin l)).erase i, (1 + u / a j)) • (1 / a i)) u := by
    refine HasDerivAt.fun_finsetProd fun i _ ↦ ?_
    simpa using ((hasDerivAt_id u).div_const (a i)).const_add (1 : ℝ)
  rw [eulerDerivOp_apply, hderiv.deriv, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hprod :=
    (Finset.mul_prod_erase (Finset.univ : Finset (Fin l)) (fun j ↦ 1 + u / a j)
      (Finset.mem_univ i)).symm
  rw [smul_eq_mul, hprod]
  have hai := ha i
  have hui := hu i
  have hfac : u * (1 / a i) = u / (u + a i) * (1 + u / a i) := by
    field_simp
    ring
  calc
    u * ((∏ j ∈ (Finset.univ : Finset (Fin l)).erase i, (1 + u / a j)) * (1 / a i)) =
        (u * (1 / a i)) * ∏ j ∈ (Finset.univ : Finset (Fin l)).erase i, (1 + u / a j) := by ring
    _ = (u / (u + a i) * (1 + u / a i)) *
          ∏ j ∈ (Finset.univ : Finset (Fin l)).erase i, (1 + u / a j) := by rw [hfac]
    _ = u / (u + a i) *
          ((1 + u / a i) * ∏ j ∈ (Finset.univ : Finset (Fin l)).erase i, (1 + u / a j)) := by ring

end EulerDerivOp

end Papers.arxiv_2312_03168

end
