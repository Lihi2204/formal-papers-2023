module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongying Lin, Lu Zheng, Bo Zhou, "Largest
   and Least H-Eigenvalues of Symmetric Tensors and Hypergraphs", arXiv:2306.14244,
   https://arxiv.org/abs/2306.14244. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2306_14244.InclusionExclusion

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Least H-Eigenvalue Interlacing and Perturbation Bounds

Formalizes Theorem 5.1 (`\label{bound-3}`), Example 5.1, Corollary 5.1 (`\label{lower-1}`),
Example 5.2, Theorem 5.2 (`\label{bound-4}`), and Example 5.3 from Hongying Lin, Lu Zheng, and
Bo Zhou, *Largest and Least H-Eigenvalues of Symmetric Tensors and Hypergraphs*
(`arXiv:2306.14244v1`).

## Main declarations

- **Theorem 5.1 (`\label{bound-3}`) & Example 5.1**: `minHEigenvalue_principalSubtensor_bounds`,
  `minHEigenvalue_principalSubtensor_le_div`, `example51Tensor`, `isSymmetric_example51Tensor`,
  `isZeroDiagonal_example51Tensor`, `interlacingRemainder_example51Tensor`, `example51_bounds`.
- **Corollary 5.1 (`\label{lower-1}`), Single-Edge Lemma & Example 5.2**:
  `hypergraphMinHEigenvalue_deleteVertices_bounds`,
  `hypergraphMinHEigenvalue_deleteVertices_le_div`,
  `hypergraphMinHEigenvalue_eq_neg_one_of_card_edges_eq_one`, `example52Hypergraph`,
  `hypergraphMinHEigenvalue_deleteVertices_example52`, `example52_remainder_eq`.
- **Theorem 5.2 (`\label{bound-4}`) & Example 5.3**:
  `hypergraphMinHEigenvalue_deleteEdges_bounds`, `example53Hypergraph`,
  `deleteEdge_example53Hypergraph`, `example53_bounds`.

## Source correspondence

- `main.tex` lines 1210–1398.

## Formalization notes

- **Corollary 5.1 (`\label{lower-1}`, line 1313) & Example 5.2 (line 1334)**: Since `G - I` is
  induced on `[n] \setminus I`, the normalized bound divides by `1 - ∑_{i ∈ I} x_i^k` under
  `∑_{i ∈ I} x_i^k ≠ 1`, rather than `∑_{i ∈ I} x_i^k`; see `README.md#formalization-notes` Item 5.
-/

public section

namespace Papers.arxiv_2306_14244

open scoped Finset Hypergraph

variable {k : ℕ} {V : Type*}

/-! ### Section 1: Theorem 5.1 (`\label{bound-3}`) and Example 5.1 -/

private lemma sum_pow_eq_one_of_even [Fintype V] {x : V → ℝ} (hk_even : Even k)
    (hx : x ∈ lpNormSphere k V) : ∑ i : V, x i ^ k = 1 := by
  simpa [hk_even.pow_abs] using mem_lpNormSphere_iff.mp hx
private lemma rpow_natCast_inv_cancel {a : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : 1 ≤ m) :
    (a ^ m) ^ (1 / (m : ℝ)) = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha,
    mul_one_div_cancel (Nat.cast_pos.mpr hm).ne', Real.rpow_one]
private lemma rpow_inv_natCast_cancel {a : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : 1 ≤ m) :
    (a ^ (1 / (m : ℝ))) ^ m = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha,
    one_div_mul_cancel (Nat.cast_pos.mpr hm).ne', Real.rpow_one]
private lemma minHEigenvalue_le_neg_one_of_nonempty [Fintype V] (hk_even : Even k) (hk : 2 ≤ k)
    {G : TauCeti.UniformHypergraph k V} (hne : G.edges.Nonempty) :
    hypergraphMinHEigenvalue G ≤ -1 := by
  rw [hypergraphMinHEigenvalue_def]
  exact G.toHypergraph.minHEigenvalue_le_neg_one hk_even hk G.isUniform_toHypergraph
    (by
      rw [← G.toHypergraph.card_edgeFinset, edgeFinset_toHypergraph]
      exact Finset.one_le_card.mpr hne)

/-- Two-sided interlacing bounds for the least H-eigenvalue of a principal subtensor `A[I]` of an
even-order (`2 ≤ k`) zero-diagonal symmetric tensor `A` using a least eigenvector `x`. -/
theorem minHEigenvalue_principalSubtensor_bounds [Fintype V] [DecidableEq V] (hk_even : Even k)
    (hk : 2 ≤ k) {A : Hypermatrix k V ℝ} (hZero : IsZeroDiagonal A) (hSym : A.IsSymmetric)
    {x : V → ℝ} (hx : IsLeastTensorEigenvector A x) {I : Finset V} (hI : I.Nonempty) :
    A.minHEigenvalue ≤ (principalSubtensor A I).minHEigenvalue ∧
      (principalSubtensor A I).minHEigenvalue ≤
        A.minHEigenvalue * (1 - (k : ℝ) * ∑ i ∈ Finset.univ \ I, x i ^ k) -
          interlacingRemainder A I x := by
  have : Nonempty I := hI.to_subtype; have : Nonempty V := ⟨hI.choose⟩
  rcases (isLeastTensorEigenvector_iff A x).mp hx with ⟨hx_sph, hx_eig⟩
  refine ⟨?_, (minHEigenvalue_principalSubtensor_eq_zeroOutside hk_even hk hZero hSym hI).trans_le
    (((isLeast_eval_lpNormSphere hk_even hk (isSymmetric_zeroOutside hSym I)).2
      ⟨x, hx_sph, rfl⟩).trans_eq (eval_zeroOutside_eq_of_isEigenvector hk hSym hx_eig
      (sum_pow_eq_one_of_even hk_even hx_sph) I))⟩
  obtain ⟨y, hy_sph, _, hy_min⟩ :=
    Hypermatrix.exists_min_isEigenvector hk_even hk (isSymmetric_principalSubtensor hSym I)
  have hleast :
      IsLeast ((principalSubtensor A I).eval '' Hypermatrix.lpUnitSphere k I)
        ((principalSubtensor A I).eval y) :=
    ⟨⟨y, hy_sph, rfl⟩, by rintro _ ⟨w, hw, rfl⟩; exact hy_min w hw⟩
  have hy_eq : (principalSubtensor A I).eval y = (principalSubtensor A I).minHEigenvalue := by
    rw [Hypermatrix.minHEigenvalue_eq_sInf_lpUnitSphere hk_even hk
      (isSymmetric_principalSubtensor hSym I), hleast.csInf_eq]
  have hz_sph : extendByZero I y ∈ lpNormSphere k V :=
    (lpNormSphere_eq_lpUnitSphere_of_even (V := V) hk_even).symm ▸
      extendByZero_mem_lpUnitSphere (by omega) hy_sph
  have heval_z : A.eval (extendByZero I y) = (principalSubtensor A I).minHEigenvalue := by
    have := eval_sub_zeroOutside_extendByZero A I y
    have := Hypermatrix.eval_sub A (zeroOutside A I) (extendByZero I y)
    rw [← hy_eq, ← eval_zeroOutside_extendByZero A I y]; linarith
  exact heval_z ▸ (isLeast_eval_lpNormSphere hk_even hk hSym).2 ⟨_, hz_sph, rfl⟩

/-- Strengthened Rayleigh-quotient upper bound for `(principalSubtensor A I).minHEigenvalue` when
`∑ i ∈ I, x i ^ k ≠ 0`. -/
theorem minHEigenvalue_principalSubtensor_le_div [Fintype V] [DecidableEq V] (hk_even : Even k)
    (hk : 2 ≤ k) {A : Hypermatrix k V ℝ} (hSym : A.IsSymmetric)
    {x : V → ℝ} (hx : IsLeastTensorEigenvector A x) {I : Finset V} (hI : I.Nonempty)
    (hsum_ne : ∑ i ∈ I, x i ^ k ≠ 0) :
    (principalSubtensor A I).minHEigenvalue ≤
      (A.minHEigenvalue * (1 - (k : ℝ) * ∑ i ∈ Finset.univ \ I, x i ^ k) -
        interlacingRemainder A I x) / (∑ i ∈ I, x i ^ k) := by
  have : Nonempty I := hI.to_subtype
  rcases (isLeastTensorEigenvector_iff A x).mp hx with ⟨hx_sph, hx_eig⟩
  have hray := (principalSubtensor A I).minHEigenvalue_mul_sum_pow_le hk_even hk
    (isSymmetric_principalSubtensor hSym I) (restrictVec I x)
  rw [show (∑ i : I, restrictVec I x i ^ k) = ∑ i ∈ I, x i ^ k by
      simpa [restrictVec_apply] using Finset.sum_coe_sort I (fun v ↦ x v ^ k),
    ← eval_zeroOutside_eq_eval_principalSubtensor, eval_zeroOutside_eq_of_isEigenvector hk
      hSym hx_eig (sum_pow_eq_one_of_even hk_even hx_sph) I] at hray
  exact (le_div_iff₀ (lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hk_even.pow_nonneg (x i))
    hsum_ne.symm)).mpr hray

/-- Explicit order-`4`, dimension-`3` zero-diagonal symmetric tensor whose entries are `1` on
permutations of `(0, 0, 1, 1)`, `3` on permutations of `(0, 1, 1, 1)` and `(2, 1, 1, 1)`, and `0`
elsewhere. -/
def example51Tensor : Hypermatrix 4 (Fin 3) ℝ := fun m ↦
  (((let c0 := #(Finset.univ.filter fun j : Fin 4 ↦ m j = 0)
     let c1 := #(Finset.univ.filter fun j : Fin 4 ↦ m j = 1)
     let c2 := #(Finset.univ.filter fun j : Fin 4 ↦ m j = 2)
     if c0 = 2 ∧ c1 = 2 then 1 else if (c0 = 1 ∧ c1 = 3) ∨ (c2 = 1 ∧ c1 = 3) then 3 else 0) : ℕ) :
    ℝ)

private def example51Val (m : Fin 4 → Fin 3) : ℕ :=
  let c0 := #(Finset.univ.filter fun j : Fin 4 ↦ m j = 0)
  let c1 := #(Finset.univ.filter fun j : Fin 4 ↦ m j = 1)
  let c2 := #(Finset.univ.filter fun j : Fin 4 ↦ m j = 2)
  if c0 = 2 ∧ c1 = 2 then 1 else if (c0 = 1 ∧ c1 = 3) ∨ (c2 = 1 ∧ c1 = 3) then 3 else 0
private lemma example51Tensor_apply (m : Fin 4 → Fin 3) :
    example51Tensor m = (example51Val m : ℝ) := by rfl

/-- `example51Tensor` is symmetric. -/
theorem isSymmetric_example51Tensor : example51Tensor.IsSymmetric := fun σ m ↦ by
  have hcard : ∀ v : Fin 3, #(Finset.univ.filter fun j : Fin 4 ↦ m (σ j) = v) =
      #(Finset.univ.filter fun j : Fin 4 ↦ m j = v) := fun v ↦
    Finset.card_bij (fun j _ ↦ σ j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun j hj ↦ ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.mp hj).2⟩, σ.apply_symm_apply j⟩)
  simp only [example51Tensor_apply, example51Val, Function.comp_apply, hcard]

/-- `example51Tensor` is zero-diagonal. -/
theorem isZeroDiagonal_example51Tensor : IsZeroDiagonal example51Tensor :=
  (isZeroDiagonal_iff _).mpr fun i ↦ by fin_cases i <;> simp [example51Tensor_apply, example51Val]

/-- Exact evaluation of the interlacing remainder of `example51Tensor` on `I = {1, 2}`:
`interlacingRemainder example51Tensor {1, 2} x = -6 * x 0 ^ 2 * x 1 ^ 2`. -/
theorem interlacingRemainder_example51Tensor (x : Fin 3 → ℝ) :
    interlacingRemainder example51Tensor ({1, 2} : Finset (Fin 3)) x = -6 * x 0 ^ 2 * x 1 ^ 2 := by
  have hz3 : ∀ idx : Fin 4 → Fin 3,
      (∀ r : Fin 4, r.1 < 3 → idx r ∉ ({1, 2} : Finset (Fin 3))) → example51Val idx = 0 := by decide
  have hs34 : ∀ s, 3 ≤ s → sliceSum example51Tensor ({1, 2} : Finset (Fin 3)) s x = 0 := fun s hs ↦
    (sliceSum_apply _ _ _ _).trans (Finset.sum_eq_zero fun idx _ ↦ by
      split_ifs with h
      · rw [example51Tensor_apply, hz3 idx fun r hr ↦ h r (by omega), Nat.cast_zero, zero_mul]
      · rfl)
  have hs2 : sliceSum example51Tensor ({1, 2} : Finset (Fin 3)) 2 x = x 0 ^ 2 * x 1 ^ 2 := by
    rw [sliceSum_apply]; let t : Fin 4 → Fin 3 := ![0, 0, 1, 1]
    have hzne : ∀ idx : Fin 4 → Fin 3, idx ≠ t →
        (∀ r : Fin 4, r.1 < 2 → idx r ∉ ({1, 2} : Finset (Fin 3))) → example51Val idx = 0 := by
      decide
    rw [Finset.sum_eq_single t (fun idx _ hne ↦ by
      split_ifs with h
      · rw [example51Tensor_apply, hzne idx hne h, Nat.cast_zero, zero_mul]
      · rfl) (fun h ↦ absurd (Finset.mem_univ t) h),
      ite_eq_left (by decide : ∀ r : Fin 4, r.1 < 2 → t r ∉ ({1, 2} : Finset (Fin 3))),
      example51Tensor_apply, show example51Val t = 1 by decide, Nat.cast_one, one_mul,
      Fin.prod_univ_four]; simp [t]; ring
  rw [interlacingRemainder_def, show Finset.Icc 1 (4 - 1) = {1, 2, 3} by decide,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), hs2, hs34 3 le_rfl, hs34 4 (by omega)]
  norm_num [Nat.choose]; ring

/-- Instantiation of the principal-subtensor interlacing bounds on `example51Tensor` with
`I = {1, 2}`. -/
theorem example51_bounds {x : Fin 3 → ℝ} (hx : IsLeastTensorEigenvector example51Tensor x) :
    example51Tensor.minHEigenvalue ≤ (principalSubtensor example51Tensor {1, 2}).minHEigenvalue ∧
      (principalSubtensor example51Tensor {1, 2}).minHEigenvalue ≤
        example51Tensor.minHEigenvalue * (1 - 4 * x 0 ^ 4) + 6 * x 0 ^ 2 * x 1 ^ 2 ∧
      (x 1 ^ 4 + x 2 ^ 4 ≠ 0 →
        (principalSubtensor example51Tensor {1, 2}).minHEigenvalue ≤
          (example51Tensor.minHEigenvalue * (1 - 4 * x 0 ^ 4) + 6 * x 0 ^ 2 * x 1 ^ 2) /
            (x 1 ^ 4 + x 2 ^ 4)) := by
  have hI : ({1, 2} : Finset (Fin 3)).Nonempty := ⟨1, by simp⟩
  have hcomp : Finset.univ \ ({1, 2} : Finset (Fin 3)) = {0} := by decide
  have hb := minHEigenvalue_principalSubtensor_bounds (by decide : Even 4) (by decide : 2 ≤ 4)
    isZeroDiagonal_example51Tensor isSymmetric_example51Tensor hx hI
  rw [hcomp, Finset.sum_singleton, interlacingRemainder_example51Tensor] at hb; norm_num at hb
  refine ⟨hb.1, by linarith [hb.2], fun hne ↦ ?_⟩
  have hsumI : (∑ i ∈ ({1, 2} : Finset (Fin 3)), x i ^ 4) = x 1 ^ 4 + x 2 ^ 4 :=
    Finset.sum_pair (by decide)
  have hd := minHEigenvalue_principalSubtensor_le_div (by decide : Even 4) (by decide : 2 ≤ 4)
    isSymmetric_example51Tensor hx hI (hsumI.symm ▸ hne)
  rw [hcomp, Finset.sum_singleton, interlacingRemainder_example51Tensor, hsumI] at hd
  norm_num at hd; linarith

/-! ### Section 2: Corollary 5.1 (`\label{lower-1}`), Single-Edge Lemma, and Example 5.2 -/

/-- Two-sided bounds for the least H-eigenvalue `λ(G - I)` of a vertex-deleted even-order
`k`-uniform hypergraph (`2 ≤ k`) in terms of a least eigenvector `x` of `G`. -/
theorem hypergraphMinHEigenvalue_deleteVertices_bounds [Fintype V] [DecidableEq V]
    (hk_even : Even k) (hk : 2 ≤ k) (G : TauCeti.UniformHypergraph k V) {x : V → ℝ}
    (hx : IsLeastEigenvector G x) {I : Finset V} (hI_ne : I ≠ Finset.univ) :
    hypergraphMinHEigenvalue G ≤ hypergraphMinHEigenvalue (deleteVertices G I) ∧
      hypergraphMinHEigenvalue (deleteVertices G I) ≤
        hypergraphMinHEigenvalue G * (1 - (k : ℝ) * ∑ i ∈ I, x i ^ k) +
          (k : ℝ) * ∑ j ∈ Finset.Icc 2 k,
            ∑ e ∈ G.edges.filter (fun e ↦ #(e ∩ I) = j), ((j : ℝ) - 1) * edgeMonomial x e := by
  have hb := minHEigenvalue_principalSubtensor_bounds hk_even hk (isZeroDiagonal_adjTensor hk G)
    (isSymmetric_adjTensor G) ((isLeastEigenvector_def G x).mp hx) (Finset.sdiff_nonempty.mpr
      fun h ↦ hI_ne (Finset.eq_univ_iff_forall.mpr fun v ↦ h (Finset.mem_univ v)))
  rwa [← adjTensor_deleteVertices, ← hypergraphMinHEigenvalue_eq_adjTensor,
    ← hypergraphMinHEigenvalue_eq_adjTensor, show Finset.univ \ (Finset.univ \ I) = I by ext; simp,
    sub_eq_add_neg, neg_interlacingRemainder_adjTensor hk G I x] at hb

/-- Strengthened upper bound for `λ(G - I)` dividing by `1 - ∑_{i ∈ I} x_i^k` when
`∑_{i ∈ I} x_i^k ≠ 1`. -/
theorem hypergraphMinHEigenvalue_deleteVertices_le_div [Fintype V] [DecidableEq V]
    (hk_even : Even k) (hk : 2 ≤ k) (G : TauCeti.UniformHypergraph k V) {x : V → ℝ}
    (hx : IsLeastEigenvector G x) {I : Finset V} (hI_ne : I ≠ Finset.univ)
    (hsum_ne : ∑ i ∈ I, x i ^ k ≠ 1) :
    hypergraphMinHEigenvalue (deleteVertices G I) ≤
      (hypergraphMinHEigenvalue G * (1 - (k : ℝ) * ∑ i ∈ I, x i ^ k) +
        (k : ℝ) * ∑ j ∈ Finset.Icc 2 k,
          ∑ e ∈ G.edges.filter (fun e ↦ #(e ∩ I) = j), ((j : ℝ) - 1) * edgeMonomial x e) /
        (1 - ∑ i ∈ I, x i ^ k) := by
  have hsum_all := sum_pow_eq_one_of_even hk_even ((isLeastEigenvector_iff G x).mp hx).1
  have hsum_comp : ∑ i ∈ Finset.univ \ I, x i ^ k = 1 - ∑ i ∈ I, x i ^ k := by
    linarith [Finset.sum_sdiff (Finset.subset_univ I) (f := fun v ↦ x v ^ k)]
  have hd := minHEigenvalue_principalSubtensor_le_div hk_even hk (isSymmetric_adjTensor G)
    ((isLeastEigenvector_def G x).mp hx) (Finset.sdiff_nonempty.mpr fun h ↦
      hI_ne (Finset.eq_univ_iff_forall.mpr fun v ↦ h (Finset.mem_univ v)))
    (by rw [hsum_comp]; exact sub_ne_zero.mpr hsum_ne.symm)
  rwa [← adjTensor_deleteVertices, ← hypergraphMinHEigenvalue_eq_adjTensor,
    ← hypergraphMinHEigenvalue_eq_adjTensor, show Finset.univ \ (Finset.univ \ I) = I by ext; simp,
    sub_eq_add_neg, neg_interlacingRemainder_adjTensor hk G I x, hsum_comp] at hd

/-- Any even-order `k`-uniform hypergraph (`2 ≤ k`) with a single hyperedge has least H-eigenvalue
equal to `-1`. -/
theorem hypergraphMinHEigenvalue_eq_neg_one_of_card_edges_eq_one [Fintype V] (hk_even : Even k)
    (hk : 2 ≤ k) {G : TauCeti.UniformHypergraph k V} (h1 : #G.edges = 1) :
    hypergraphMinHEigenvalue G = -1 := by
  classical
  obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp h1
  have he_card : #e = k := G.edge_card e (he_eq ▸ Finset.mem_singleton_self e)
  have : Nonempty V := by obtain ⟨v, _⟩ := Finset.card_pos.mp (by omega : 0 < #e); exact ⟨v⟩
  refine le_antisymm (minHEigenvalue_le_neg_one_of_nonempty hk_even hk
    (he_eq ▸ Finset.singleton_nonempty e)) ?_
  obtain ⟨⟨x, hx_sph, hx_eq⟩, _⟩ := isLeast_eval_lpNormSphere hk_even hk (isSymmetric_adjTensor G)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have ham := Real.geom_mean_le_arith_mean_weighted e (fun _ ↦ 1 / (k : ℝ)) (fun v ↦ x v ^ k)
    (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, he_card, nsmul_eq_mul]; field_simp [hk_pos.ne'])
    (fun v _ ↦ hk_even.pow_nonneg (x v))
  have hprod : (∏ v ∈ e, (x v ^ k) ^ (1 / (k : ℝ))) = |edgeMonomial x e| := by
    rw [edgeMonomial_apply, Finset.abs_prod]
    exact Finset.prod_congr rfl fun v _ ↦ by
      rw [← hk_even.pow_abs (x v), rpow_natCast_inv_cancel (abs_nonneg _) (by omega)]
  have habs_le : |edgeMonomial x e| ≤ 1 / (k : ℝ) :=
    (by rwa [← hprod, Finset.mul_sum] : |edgeMonomial x e| ≤ (1 / (k : ℝ)) * ∑ v ∈ e, x v ^ k).trans
      ((mul_le_mul_of_nonneg_left ((Finset.sum_le_univ_sum_of_nonneg fun v ↦
        hk_even.pow_nonneg (x v)).trans_eq (sum_pow_eq_one_of_even hk_even hx_sph))
        (by positivity)).trans_eq (mul_one _))
  have hmul := mul_le_mul_of_nonneg_left (abs_le.mp habs_le).1 hk_pos.le
  rw [hypergraphMinHEigenvalue_eq_adjTensor, ← hx_eq, eval_adjTensor_eq (by omega), he_eq,
    Finset.sum_singleton]
  have : (k : ℝ) * -(1 / (k : ℝ)) = -1 := by field_simp [hk_pos.ne']
  linarith

/-- Concrete `4`-uniform hypergraph on `Fin 6` with `3` edges
`{{0, 1, 2, 3}, {2, 3, 4, 5}, {0, 2, 3, 4}}`. -/
def example52Hypergraph : TauCeti.UniformHypergraph 4 (Fin 6) where
  edges := {{0, 1, 2, 3}, {2, 3, 4, 5}, {0, 2, 3, 4}}
  edge_card := by decide

lemma example52Hypergraph_edges_def :
    example52Hypergraph.edges = {{0, 1, 2, 3}, {2, 3, 4, 5}, {0, 2, 3, 4}} := by rfl

/-- Deleting vertices `{4, 5}` from `example52Hypergraph` leaves a single `4`-edge, so its least
H-eigenvalue is `-1`. -/
theorem hypergraphMinHEigenvalue_deleteVertices_example52 :
    hypergraphMinHEigenvalue (deleteVertices example52Hypergraph ({4, 5} : Finset (Fin 6))) = -1 :=
  hypergraphMinHEigenvalue_eq_neg_one_of_card_edges_eq_one (by decide) (by decide)
    (by rw [deleteVertices_def, induceSubtype_def, example52Hypergraph_edges_def]; decide)

/-- Exact simplification of the hypergraph remainder sum on `example52Hypergraph` with
`I = {4, 5}`. -/
theorem example52_remainder_eq (x : Fin 6 → ℝ) :
    ((4 : ℝ) * ∑ j ∈ Finset.Icc 2 4,
        ∑ e ∈ example52Hypergraph.edges.filter (fun e ↦ #(e ∩ ({4, 5} : Finset (Fin 6))) = j),
          ((j : ℝ) - 1) * edgeMonomial x e) =
      4 * (x 2 * x 3 * x 4 * x 5) := by
  rw [show Finset.Icc 2 4 = {2, 3, 4} by decide,
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_pair (by decide : (3 : ℕ) ≠ 4),
    show example52Hypergraph.edges.filter (fun e ↦ #(e ∩ ({4, 5} : Finset (Fin 6))) = 2) =
      {{2, 3, 4, 5}} by rw [example52Hypergraph_edges_def]; decide,
    show example52Hypergraph.edges.filter (fun e ↦ #(e ∩ ({4, 5} : Finset (Fin 6))) = 3) = ∅ by
      rw [example52Hypergraph_edges_def]; decide,
    show example52Hypergraph.edges.filter (fun e ↦ #(e ∩ ({4, 5} : Finset (Fin 6))) = 4) = ∅ by
      rw [example52Hypergraph_edges_def]; decide]
  simp only [Finset.sum_singleton, Finset.sum_empty, add_zero, Nat.cast_ofNat, edgeMonomial_apply]
  have hp : (∏ w ∈ ({2, 3, 4, 5} : Finset (Fin 6)), x w) = x 2 * x 3 * x 4 * x 5 := by
    simp [Finset.prod_insert, mul_assoc]
  rw [hp]; ring

/-! ### Section 3: Theorem 5.2 (`\label{bound-4}`) and Example 5.3 -/

/-- Two-sided bounds for the least H-eigenvalue `λ(G - E)` after deleting a subset `E ⊆ G.edges`
from an even-order `k`-uniform hypergraph `G` (`2 ≤ k`). -/
theorem hypergraphMinHEigenvalue_deleteEdges_bounds [Fintype V] [DecidableEq V] [Nonempty V]
    (hk_even : Even k) (hk : 2 ≤ k) (G : TauCeti.UniformHypergraph k V) {E : Finset (Finset V)}
    (hE : E ⊆ G.edges) {x y : V → ℝ} (hx : IsLeastEigenvector G x)
    (hy : IsLeastEigenvector (deleteEdges G E) y) :
    hypergraphMinHEigenvalue G - (k : ℝ) * ∑ e ∈ E, edgeMonomial y e ≤
        hypergraphMinHEigenvalue (deleteEdges G E) ∧
      hypergraphMinHEigenvalue (deleteEdges G E) ≤
        hypergraphMinHEigenvalue G - (k : ℝ) * ∑ e ∈ E, edgeMonomial x e := by
  rcases (isLeastEigenvector_iff G x).mp hx with ⟨hx_sph, hx_eig⟩
  rcases (isLeastEigenvector_iff (deleteEdges G E) y).mp hy with ⟨hy_sph, hy_eig⟩
  have := (hx_eig.eval_eq (by omega)).trans (by rw [sum_pow_eq_one_of_even hk_even hx_sph, mul_one])
  have := (hy_eig.eval_eq (by omega)).trans (by rw [sum_pow_eq_one_of_even hk_even hy_sph, mul_one])
  have hsplit : ∀ z : V → ℝ, (adjTensor (deleteEdges G E)).eval z +
      (k : ℝ) * ∑ e ∈ E, edgeMonomial z e = (adjTensor G).eval z := fun z ↦ by
    rw [eval_adjTensor_eq (by omega), eval_adjTensor_eq (by omega), edges_deleteEdges,
      ← mul_add, Finset.sum_sdiff hE]
  have := (hypergraphMinHEigenvalue_le_eval_le_spectralRadius_of_even hk_even hk G hy_sph).1
  have := (hypergraphMinHEigenvalue_le_eval_le_spectralRadius_of_even hk_even hk
    (deleteEdges G E) hx_sph).1
  exact ⟨by linarith [hsplit y], by linarith [hsplit x]⟩

/-- Concrete `4`-uniform hypergraph on `Fin 6` with `4` edges obtained by adding `{0, 1, 3, 4}`
to `example52Hypergraph`. -/
def example53Hypergraph : TauCeti.UniformHypergraph 4 (Fin 6) where
  edges := {{0, 1, 2, 3}, {2, 3, 4, 5}, {0, 2, 3, 4}, {0, 1, 3, 4}}
  edge_card := by decide

lemma example53Hypergraph_edges_def :
    example53Hypergraph.edges = {{0, 1, 2, 3}, {2, 3, 4, 5}, {0, 2, 3, 4}, {0, 1, 3, 4}} := by rfl

/-- Deleting the edge `{0, 1, 3, 4}` from `example53Hypergraph` yields `example52Hypergraph`. -/
theorem deleteEdge_example53Hypergraph :
    deleteEdge example53Hypergraph {0, 1, 3, 4} = example52Hypergraph := by
  ext e; rw [deleteEdge_def, edges_deleteEdges, example53Hypergraph_edges_def,
    example52Hypergraph_edges_def]; revert e; decide

/-- Instantiation of the edge-deletion least H-eigenvalue bounds on `example53Hypergraph` deleting
the single edge `{0, 1, 2, 3}`. -/
theorem example53_bounds {x y : Fin 6 → ℝ} (hx : IsLeastEigenvector example53Hypergraph x)
    (hy : IsLeastEigenvector (deleteEdge example53Hypergraph {0, 1, 2, 3}) y) :
    hypergraphMinHEigenvalue example53Hypergraph - 4 * (y 0 * y 1 * y 2 * y 3) ≤
        hypergraphMinHEigenvalue (deleteEdge example53Hypergraph {0, 1, 2, 3}) ∧
      hypergraphMinHEigenvalue (deleteEdge example53Hypergraph {0, 1, 2, 3}) ≤
        hypergraphMinHEigenvalue example53Hypergraph - 4 * (x 0 * x 1 * x 2 * x 3) := by
  have hE : ({{0, 1, 2, 3}} : Finset (Finset (Fin 6))) ⊆ example53Hypergraph.edges := by
    rw [example53Hypergraph_edges_def]; decide
  have hb := hypergraphMinHEigenvalue_deleteEdges_bounds (by decide : Even 4) (by decide : 2 ≤ 4)
    example53Hypergraph hE hx (by rwa [← deleteEdge_def])
  rw [← deleteEdge_def] at hb
  have hp : ∀ z : Fin 6 → ℝ,
      ((4 : ℕ) : ℝ) * ∑ e ∈ ({{0, 1, 2, 3}} : Finset (Finset (Fin 6))), edgeMonomial z e =
        4 * (z 0 * z 1 * z 2 * z 3) := fun z ↦ by
    rw [Finset.sum_singleton, edgeMonomial_apply, Nat.cast_ofNat,
      show (∏ w ∈ ({0, 1, 2, 3} : Finset (Fin 6)), z w) = z 0 * z 1 * z 2 * z 3 by
        simp [Finset.prod_insert]; ring]
  rwa [hp x, hp y] at hb

end Papers.arxiv_2306_14244
