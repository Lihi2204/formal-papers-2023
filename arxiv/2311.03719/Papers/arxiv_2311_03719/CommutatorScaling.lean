module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitar Trenev, Pauline J Ollitrault,
   Stuart M. Harwood, Tanvi P. Gujarati, Sumathy Raman, Antonio Mezzacapo, Sarah Mostame,
   "Refining resource estimation for the quantum computation of vibrational molecular spectra
   through Trotter error analysis", arXiv:2311.03719, https://arxiv.org/abs/2311.03719, DOI:
   https://doi.org/10.22331/q-2025-02-11-1630. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03719.NestedCommutator

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Commutator Scaling, Splitting Bounds, and Recursive Second-Order Bounds

This module formalizes Sections 3.1 and 3.3 of Trenev et al.,
`arXiv:2311.03719`: the `p`-th order commutator scaling functional `α_p(S)` (`eq:comm_scaling`),
the weight sum `N(S)`, scaling homogeneity (`main.tex:431`), and the crude, binomial-splitting,
and recursive second-order bounds (`eq:crude_bound`, `eq:first_approx`, Eqs. (25)–(26)).

In `main.tex:603, 818-821, 839, 856-862`, the literal upper bounds omit the commutator-triangle
factors `2^p` (respectively `2^p`, `2^2 = 4`, and `2^1 = 2`) arising from
`‖[A, B]‖ ≤ 2 ‖A‖ ‖B‖`. This module proves explicit counterexamples to all four literal
inequalities on single-qubit weighted Pauli strings (including exact threshold splits
`S_big = {i | |c_i| > tol}`, `S_small = {i | |c_i| ≤ tol}`) together with the sharp repaired
inequalities and the tightness comparison showing the recursive bound always dominates the crude
cross-term bound.

## Main definitions

* `Papers.arxiv_2311_03719.commutatorScaling`:
  `α_p(S) = ∑_{i_0,...,i_p ∈ S} ‖[H_{i_p}, ... [H_{i_1}, H_{i_0}]]‖`.
* `Papers.arxiv_2311_03719.weightSum`: `N(S) = ∑_{i ∈ S} ‖H_i‖`.
* `Papers.arxiv_2311_03719.secondOrderCrossSum`: the single-`S_small`, double-`S_big` cross-term
  sum of Eqs. (25)–(26).

## Main results

* `Papers.arxiv_2311_03719.commutatorScaling_smul`: homogeneity `α_p(c H) = ‖c‖^{p+1} α_p(H)`.
* `Papers.arxiv_2311_03719.commutatorScaling_le_crude_bound` and
  `Papers.arxiv_2311_03719.crude_bound_literal_false`: repaired Eq. (21) (`2^p N(S)^{p+1}`)
  and counterexample to the literal bound `N(S)^{p+1}`.
* `Papers.arxiv_2311_03719.commutatorScaling_mono`,
  `Papers.arxiv_2311_03719.commutatorScaling_le_splitting_binomial`, and
  `Papers.arxiv_2311_03719.splitting_upper_bound_literal_false`: Eq. (24) lower bound, repaired
  binomial upper bound, boundary specializations, and counterexample to the literal upper bound.
* `Papers.arxiv_2311_03719.secondOrderCrossSum_le_crude`,
  `Papers.arxiv_2311_03719.secondOrderCrossSum_le_recursive`,
  `Papers.arxiv_2311_03719.secondOrderCrossSum_le_recursive_relaxed`,
  `Papers.arxiv_2311_03719.recursive_bound_le_crude_bound`,
  `Papers.arxiv_2311_03719.commutatorScaling_two_le_recursive`, and
  `Papers.arxiv_2311_03719.secondOrderCrossSum_bounds_literal_false_and_sharp`:
  repaired Eqs. (25)–(26), full sharpened `p = 2` bound, dominance over the crude bound, and
  threshold-split counterexample / sharpness witness.
-/

public section

namespace Papers.arxiv_2311_03719

open Matrix Finset
open scoped Matrix.Norms.L2Operator

/-! ### Commutator scaling `α_p(S)` and weight sum `N(S)` -/

/-- The `p`-th order commutator scaling functional (`eq:comm_scaling`, `main.tex:573-585`):
`α_p(S) = ∑_{i_0, ..., i_p ∈ S} ‖[H_{i_p}, [H_{i_{p-1}}, ..., [H_{i_1}, H_{i_0}]]]‖`. -/
noncomputable def commutatorScaling {α R : Type*} [NormedRing R] (H : α → R) (p : ℕ)
    (S : Finset α) : ℝ :=
  ∑ f : Fin (p + 1) → S, ‖nestedCommutator (fun k ↦ H (f k).1)‖

/-- Sum of operator norms `N(S) = ∑_{i ∈ S} ‖H_i‖` (`main.tex:598`). -/
noncomputable def weightSum {α R : Type*} [NormedRing R] (H : α → R) (S : Finset α) : ℝ :=
  ∑ i ∈ S, ‖H i‖

/-- For real-weighted Pauli strings, `N(S) = ∑_{i ∈ S} |c_i|` (`main.tex:598`). -/
theorem weightSum_weightedPauliString {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : α → WeightedPauliString ι) (S : Finset α) :
    weightSum (fun i ↦ (w i).toMatrix) S = ∑ i ∈ S, |(w i).coeff| := by
  unfold weightSum
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (w i).l2_opNorm_toMatrix

/-- `weightSum H S` is nonnegative. -/
theorem weightSum_nonneg {α R : Type*} [NormedRing R] (H : α → R) (S : Finset α) :
    0 ≤ weightSum H S :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- `commutatorScaling H p S` is nonnegative. -/
theorem commutatorScaling_nonneg {α R : Type*} [NormedRing R] (H : α → R) (p : ℕ)
    (S : Finset α) : 0 ≤ commutatorScaling H p S :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- On the empty index set, `N(∅) = 0`. -/
@[simp]
theorem weightSum_empty {α R : Type*} [NormedRing R] (H : α → R) :
    weightSum H (∅ : Finset α) = 0 := by
  simp [weightSum]

/-- On the empty index set, `α_p(∅) = 0`. -/
@[simp]
theorem commutatorScaling_empty {α R : Type*} [NormedRing R] (H : α → R) (p : ℕ) :
    commutatorScaling H p (∅ : Finset α) = 0 := by
  unfold commutatorScaling
  have hEmpty : IsEmpty (Fin (p + 1) → (∅ : Finset α)) :=
    ⟨fun f ↦ Finset.notMem_empty (f 0).1 (f 0).2⟩
  exact Fintype.sum_empty _

/-- Additivity of `weightSum` on a disjoint union `S_big ∪ S_small`. -/
theorem weightSum_union_of_disjoint {α R : Type*} [NormedRing R] [DecidableEq α]
    (H : α → R) {S₁ S₂ : Finset α} (hDisj : Disjoint S₁ S₂) :
    weightSum H (S₁ ∪ S₂) = weightSum H S₁ + weightSum H S₂ :=
  Finset.sum_union hDisj

private lemma nestedCommutator_smul {𝕜 R : Type*} [CommRing 𝕜] [Ring R] [Algebra 𝕜 R] :
    ∀ {p : ℕ} (c : 𝕜) (P : Fin (p + 1) → R),
      nestedCommutator (fun k ↦ c • P k) = c ^ (p + 1) • nestedCommutator P
  | 0, c, P => by
    simp
  | p + 1, c, P => by
    rw [nestedCommutator_succ, nestedCommutator_succ,
      nestedCommutator_smul c (fun k : Fin (p + 1) ↦ P k.castSucc),
      Ring.lie_def, Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm,
      mul_comm (c ^ (p + 1)) c, ← smul_sub, ← pow_succ']

/-- **Scaling homogeneity (`main.tex:431`)**: rescaling every Hamiltonian term by `c` scales
`α_p(S)` by `‖c‖^{p+1}`. -/
theorem commutatorScaling_smul {α 𝕜 R : Type*} [NormedField 𝕜] [NormedRing R]
    [NormedAlgebra 𝕜 R] (c : 𝕜) (H : α → R) (p : ℕ) (S : Finset α) :
    commutatorScaling (fun i ↦ c • H i) p S = ‖c‖ ^ (p + 1) * commutatorScaling H p S := by
  unfold commutatorScaling
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [nestedCommutator_smul c (fun k ↦ H (f k).1), norm_smul, norm_pow]

/-- Adding a central element `z` (such as `β • 1`) to any term does not alter the commutator
`[A + z, B]` or `[A, B + z]`. -/
theorem commutator_add_central_left {R : Type*} [Ring R] {z : R}
    (hz : ∀ x : R, z * x = x * z) (A B : R) :
    ⁅A + z, B⁆ = ⁅A, B⁆ := by
  rw [Ring.lie_def, Ring.lie_def, add_mul, mul_add, hz B]
  abel

/-- Adding a central element `z` on the right preserves the commutator. -/
theorem commutator_add_central_right {R : Type*} [Ring R] {z : R}
    (hz : ∀ x : R, z * x = x * z) (A B : R) :
    ⁅A, B + z⁆ = ⁅A, B⁆ := by
  rw [Ring.lie_def, Ring.lie_def, mul_add, add_mul, hz A]
  abel

/-- Elementary commutator norm bound `‖[A, B]‖ ≤ 2 ‖A‖ ‖B‖` in any normed ring. -/
theorem norm_commutator_le {R : Type*} [NormedRing R] (A B : R) :
    ‖⁅A, B⁆‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  rw [Ring.lie_def]
  calc
    ‖A * B - B * A‖ ≤ ‖A * B‖ + ‖B * A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ := add_le_add (norm_mul_le A B) (norm_mul_le B A)
    _ = 2 * ‖A‖ * ‖B‖ := by ring

/-- Inductive norm bound for a `p`-fold nested commutator:
`‖[P_p, ..., [P_1, P_0]]‖ ≤ 2^p ∏_{k=0}^p ‖P_k‖`. -/
theorem norm_nestedCommutator_le {R : Type*} [NormedRing R] :
    ∀ {p : ℕ} (P : Fin (p + 1) → R),
      ‖nestedCommutator P‖ ≤ (2 : ℝ) ^ p * ∏ k : Fin (p + 1), ‖P k‖
  | 0, P => by
    simp
  | p + 1, P => by
    rw [nestedCommutator_succ, Fin.prod_univ_castSucc]
    have ih := norm_nestedCommutator_le (fun k : Fin (p + 1) ↦ P k.castSucc)
    calc
      ‖⁅P (Fin.last (p + 1)), nestedCommutator (fun k : Fin (p + 1) ↦ P k.castSucc)⁆‖
          ≤ 2 * ‖P (Fin.last (p + 1))‖ *
              ‖nestedCommutator (fun k : Fin (p + 1) ↦ P k.castSucc)‖ := norm_commutator_le _ _
      _ ≤ 2 * ‖P (Fin.last (p + 1))‖ *
              ((2 : ℝ) ^ p * ∏ k : Fin (p + 1), ‖P k.castSucc‖) := by
            have hNonneg : 0 ≤ 2 * ‖P (Fin.last (p + 1))‖ := by positivity
            exact mul_le_mul_of_nonneg_left ih hNonneg
      _ = (2 : ℝ) ^ (p + 1) *
              ((∏ k : Fin (p + 1), ‖P k.castSucc‖) * ‖P (Fin.last (p + 1))‖) := by
            rw [pow_succ']
            ring

private lemma sum_prod_weight {α R : Type*} [NormedRing R] (H : α → R) (p : ℕ) (S : Finset α) :
    ∑ f : Fin (p + 1) → S, ∏ k : Fin (p + 1), ‖H (f k).1‖ = weightSum H S ^ (p + 1) := by
  have hFintype :
      (∑ f : Fin (p + 1) → S, ∏ k : Fin (p + 1), ‖H (f k).1‖) =
        ∏ _k : Fin (p + 1), ∑ x : S, ‖H x.1‖ := by
    symm
    exact Fintype.prod_sum (fun (_ : Fin (p + 1)) (x : S) ↦ ‖H x.1‖)
  rw [hFintype, Finset.prod_const, Finset.card_fin]
  congr 1
  exact Finset.sum_coe_sort S (fun i ↦ ‖H i‖)

/-! ### Repaired Eq. (21) (`eq:crude_bound`) and counterexample to literal Eq. (21) -/

/-- **Repaired Eq. (21) (`\label{eq:crude_bound}`, `main.tex:603`)**:
`α_p(S) ≤ 2^p N(S)^{p+1}` for all `p` and all operator families in a normed ring. -/
theorem commutatorScaling_le_crude_bound {α R : Type*} [NormedRing R]
    (H : α → R) (p : ℕ) (S : Finset α) :
    commutatorScaling H p S ≤ (2 : ℝ) ^ p * weightSum H S ^ (p + 1) := by
  unfold commutatorScaling
  calc
    ∑ f : Fin (p + 1) → S, ‖nestedCommutator (fun k ↦ H (f k).1)‖
        ≤ ∑ f : Fin (p + 1) → S, (2 : ℝ) ^ p * ∏ k : Fin (p + 1), ‖H (f k).1‖ :=
          Finset.sum_le_sum fun f _ ↦ norm_nestedCommutator_le _
    _ = (2 : ℝ) ^ p * ∑ f : Fin (p + 1) → S, ∏ k : Fin (p + 1), ‖H (f k).1‖ := by
          rw [← Finset.mul_sum]
    _ = (2 : ℝ) ^ p * weightSum H S ^ (p + 1) := by
          rw [sum_prod_weight]

/-! ### Repaired Eq. (24) (`eq:first_approx`) and boundary specializations -/

/-- **Eq. (24) lower bound (`\label{eq:first_approx}`, `main.tex:816`)**:
`α_p(S_big) ≤ α_p(S)` whenever `S_big ⊆ S`. -/
theorem commutatorScaling_mono {α R : Type*} [NormedRing R] (H : α → R) (p : ℕ)
    {S_big S : Finset α} (hSub : S_big ⊆ S) :
    commutatorScaling H p S_big ≤ commutatorScaling H p S := by
  classical
  unfold commutatorScaling
  let emb : (Fin (p + 1) → S_big) → (Fin (p + 1) → S) :=
    fun f k ↦ ⟨(f k).1, hSub (f k).2⟩
  have hInj : Function.Injective emb := by
    intro f g hfg
    funext k
    exact Subtype.ext (congrArg (fun x : S ↦ x.1) (congrFun hfg k))
  calc
    ∑ f : Fin (p + 1) → S_big, ‖nestedCommutator (fun k ↦ H (f k).1)‖
        = ∑ g ∈ Finset.univ.image emb, ‖nestedCommutator (fun k ↦ H (g k).1)‖ := by
          rw [Finset.sum_image (fun a _ b _ hab ↦ hInj hab)]
    _ ≤ ∑ g : Fin (p + 1) → S, ‖nestedCommutator (fun k ↦ H (g k).1)‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ ↦ norm_nonneg _)

/-- **Repaired Eq. (24) closed form (`\label{eq:first_approx}`, `main.tex:816-822`)**:
for any `S_big ⊆ S`, `α_p(S) ≤ α_p(S_big) + 2^p (N(S)^{p+1} - N(S_big)^{p+1})`. -/
theorem commutatorScaling_le_splitting_closed {α R : Type*} [NormedRing R] (H : α → R) (p : ℕ)
    {S_big S : Finset α} (hSub : S_big ⊆ S) :
    commutatorScaling H p S ≤
      commutatorScaling H p S_big +
        (2 : ℝ) ^ p * (weightSum H S ^ (p + 1) - weightSum H S_big ^ (p + 1)) := by
  classical
  unfold commutatorScaling
  let emb : (Fin (p + 1) → S_big) → (Fin (p + 1) → S) :=
    fun f k ↦ ⟨(f k).1, hSub (f k).2⟩
  have hInj : Function.Injective emb := by
    intro f g hfg
    funext k
    exact Subtype.ext (congrArg (fun x : S ↦ x.1) (congrFun hfg k))
  let bigSet : Finset (Fin (p + 1) → S) := Finset.univ.image emb
  have hSplitComm :
      ∑ f : Fin (p + 1) → S, ‖nestedCommutator (fun k ↦ H (f k).1)‖ =
        (∑ f ∈ bigSet, ‖nestedCommutator (fun k ↦ H (f k).1)‖) +
          (∑ f ∈ Finset.univ \ bigSet, ‖nestedCommutator (fun k ↦ H (f k).1)‖) := by
    rw [← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ bigSet)]
  have hBigComm :
      ∑ f ∈ bigSet, ‖nestedCommutator (fun k ↦ H (f k).1)‖ =
        ∑ f : Fin (p + 1) → S_big, ‖nestedCommutator (fun k ↦ H (f k).1)‖ :=
    Finset.sum_image (fun a _ b _ hab ↦ hInj hab)
  have hSplitProd :
      (∑ f ∈ bigSet, ∏ k : Fin (p + 1), ‖H (f k).1‖) +
          (∑ f ∈ Finset.univ \ bigSet, ∏ k : Fin (p + 1), ‖H (f k).1‖) =
        weightSum H S ^ (p + 1) := by
    rw [← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ bigSet), sum_prod_weight]
  have hBigProd :
      ∑ f ∈ bigSet, ∏ k : Fin (p + 1), ‖H (f k).1‖ = weightSum H S_big ^ (p + 1) := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ hInj hab)]
    exact sum_prod_weight H p S_big
  have hRestProd :
      ∑ f ∈ Finset.univ \ bigSet, ∏ k : Fin (p + 1), ‖H (f k).1‖ =
        weightSum H S ^ (p + 1) - weightSum H S_big ^ (p + 1) := by
    linarith
  have hRestBound :
      ∑ f ∈ Finset.univ \ bigSet, ‖nestedCommutator (fun k ↦ H (f k).1)‖ ≤
        (2 : ℝ) ^ p * (weightSum H S ^ (p + 1) - weightSum H S_big ^ (p + 1)) := by
    calc
      ∑ f ∈ Finset.univ \ bigSet, ‖nestedCommutator (fun k ↦ H (f k).1)‖
          ≤ ∑ f ∈ Finset.univ \ bigSet, (2 : ℝ) ^ p * ∏ k : Fin (p + 1), ‖H (f k).1‖ :=
            Finset.sum_le_sum fun f _ ↦ norm_nestedCommutator_le _
      _ = (2 : ℝ) ^ p * ∑ f ∈ Finset.univ \ bigSet, ∏ k : Fin (p + 1), ‖H (f k).1‖ := by
            rw [← Finset.mul_sum]
      _ = (2 : ℝ) ^ p * (weightSum H S ^ (p + 1) - weightSum H S_big ^ (p + 1)) := by
            rw [hRestProd]
  linarith

/-- Binomial identity for the non-`S_big` tail of `(N(S_big) + N(S_small))^{p+1}`. -/
theorem binomial_tail_eq {a b : ℝ} (p : ℕ) :
    (a + b) ^ (p + 1) - a ^ (p + 1) =
      ∑ k ∈ Finset.Icc 1 (p + 1),
        (Nat.choose (p + 1) k : ℝ) * a ^ (p + 1 - k) * b ^ k := by
  have hRange : Finset.range (p + 2) = insert 0 (Finset.Icc 1 (p + 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hBinom : (a + b) ^ (p + 1) =
      ∑ k ∈ Finset.range (p + 2),
        (Nat.choose (p + 1) k : ℝ) * a ^ (p + 1 - k) * b ^ k := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hBinom, hRange, Finset.sum_insert (by simp)]
  simp

/-- **Repaired Eq. (24) binomial form (`\label{eq:first_approx}`, `main.tex:816-822`)**:
for a disjoint partition `S = S_big ∪ S_small`,
`α_p(S_big) ≤ α_p(S) ≤ α_p(S_big) + 2^p ∑_{k=1}^{p+1} C(p+1, k) N(S_big)^{p+1-k} N(S_small)^k`. -/
theorem commutatorScaling_le_splitting_binomial {α R : Type*} [NormedRing R] [DecidableEq α]
    (H : α → R) (p : ℕ) {S_big S_small : Finset α} (hDisj : Disjoint S_big S_small) :
    commutatorScaling H p S_big ≤ commutatorScaling H p (S_big ∪ S_small) ∧
    commutatorScaling H p (S_big ∪ S_small) ≤
      commutatorScaling H p S_big +
        (2 : ℝ) ^ p *
          ∑ k ∈ Finset.Icc 1 (p + 1),
            (Nat.choose (p + 1) k : ℝ) *
              weightSum H S_big ^ (p + 1 - k) * weightSum H S_small ^ k := by
  refine ⟨commutatorScaling_mono H p Finset.subset_union_left, ?_⟩
  have hClosed := commutatorScaling_le_splitting_closed H p
    (Finset.subset_union_left (s₁ := S_big) (s₂ := S_small))
  rw [weightSum_union_of_disjoint H hDisj, binomial_tail_eq] at hClosed
  exact hClosed

/-- **Boundary cases of Eq. (24) (`main.tex:825-826`)**:
when `S_small = ∅` (`tol = 0`) the splitting upper bound equals `α_p(S)` exactly;
when `S_big = ∅` (`tol = ∞`) the lower bound is `0` and the upper bound reduces to the repaired
crude bound `2^p N(S)^{p+1}`. -/
theorem splitting_boundary_cases {α R : Type*} [NormedRing R] (H : α → R) (p : ℕ)
    (S : Finset α) :
    (commutatorScaling H p S +
        (2 : ℝ) ^ p * (weightSum H S ^ (p + 1) - weightSum H S ^ (p + 1)) =
      commutatorScaling H p S) ∧
    (commutatorScaling H p (∅ : Finset α) = 0 ∧
      commutatorScaling H p (∅ : Finset α) +
        (2 : ℝ) ^ p * (weightSum H S ^ (p + 1) - weightSum H (∅ : Finset α) ^ (p + 1)) =
      (2 : ℝ) ^ p * weightSum H S ^ (p + 1)) := by
  refine ⟨by ring, commutatorScaling_empty H p, ?_⟩
  simp

/-! ### Second-order (`p = 2`) cross-term bounds (Eqs. (25) and (26), `main.tex:828-863`) -/

/-- The single-`S_small`, double-`S_big` second-order commutator cross sum of Eqs. (25)–(26)
(`main.tex:832-838, 848-854`). -/
noncomputable def secondOrderCrossSum {α R : Type*} [NormedRing R] (H : α → R)
    (S_small S_big : Finset α) : ℝ :=
  ∑ i ∈ S_small, ∑ j₁ ∈ S_big, ∑ j₂ ∈ S_big,
    (‖⁅H i, ⁅H j₁, H j₂⁆⁆‖ + ‖⁅H j₁, ⁅H i, H j₂⁆⁆‖ + ‖⁅H j₂, ⁅H j₁, H i⁆⁆‖)

/-- Explicit double-sum identity for `α_1(S)`. -/
theorem commutatorScaling_one_eq_sum {α R : Type*} [NormedRing R] (H : α → R) (S : Finset α) :
    commutatorScaling H 1 S = ∑ i ∈ S, ∑ j ∈ S, ‖⁅H i, H j⁆‖ := by
  unfold commutatorScaling
  let e : (Fin 2 → S) ≃ S × S :=
    { toFun := fun f ↦ (f 1, f 0)
      invFun := fun p ↦ ![p.2, p.1]
      left_inv := fun f ↦ by
        ext k
        fin_cases k <;> rfl
      right_inv := fun ⟨a, b⟩ ↦ rfl }
  rw [Fintype.sum_equiv e _ (fun p : S × S ↦ ‖⁅H p.1.1, H p.2.1⁆‖) (fun f ↦ by simp [e]),
    Fintype.sum_prod_type]
  rw [Finset.sum_coe_sort S (fun i ↦ ∑ x : S, ‖⁅H i, H x.1⁆‖)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Finset.sum_coe_sort S (fun j ↦ ‖⁅H i, H j⁆‖)

/-- Exact four-block decomposition of `α_1(S_big ∪ S_small)` on a disjoint partition. -/
theorem commutatorScaling_one_union_disjoint {α R : Type*} [NormedRing R] [DecidableEq α]
    (H : α → R) {S_big S_small : Finset α} (hDisj : Disjoint S_big S_small) :
    commutatorScaling H 1 (S_big ∪ S_small) =
      commutatorScaling H 1 S_big + commutatorScaling H 1 S_small +
        (∑ i ∈ S_small, ∑ j ∈ S_big, ‖⁅H i, H j⁆‖) +
        (∑ j ∈ S_big, ∑ i ∈ S_small, ‖⁅H j, H i⁆‖) := by
  rw [commutatorScaling_one_eq_sum, commutatorScaling_one_eq_sum, commutatorScaling_one_eq_sum,
    Finset.sum_union hDisj]
  have h1 :
      ∑ i ∈ S_big, ∑ j ∈ S_big ∪ S_small, ‖⁅H i, H j⁆‖ =
        (∑ i ∈ S_big, ∑ j ∈ S_big, ‖⁅H i, H j⁆‖) +
          (∑ i ∈ S_big, ∑ j ∈ S_small, ‖⁅H i, H j⁆‖) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_union hDisj
  have h2 :
      ∑ i ∈ S_small, ∑ j ∈ S_big ∪ S_small, ‖⁅H i, H j⁆‖ =
        (∑ i ∈ S_small, ∑ j ∈ S_big, ‖⁅H i, H j⁆‖) +
          (∑ i ∈ S_small, ∑ j ∈ S_small, ‖⁅H i, H j⁆‖) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_union hDisj
  rw [h1, h2]
  ring

/-- **Repaired Eq. (25) (`main.tex:830-841`)**:
`secondOrderCrossSum H S_small S_big ≤ 12 N(S_small) N(S_big)^2`
(repairing the missing factor `2^2 = 4` on `3 N(S_small) N(S_big)^2`). -/
theorem secondOrderCrossSum_le_crude {α R : Type*} [NormedRing R] (H : α → R)
    (S_small S_big : Finset α) :
    secondOrderCrossSum H S_small S_big ≤ 12 * weightSum H S_small * weightSum H S_big ^ 2 := by
  unfold secondOrderCrossSum
  have hTriple : ∀ a b c : R, ‖⁅a, ⁅b, c⁆⁆‖ ≤ 4 * ‖a‖ * ‖b‖ * ‖c‖ := fun a b c ↦ by
    calc
      ‖⁅a, ⁅b, c⁆⁆‖ ≤ 2 * ‖a‖ * ‖⁅b, c⁆‖ := norm_commutator_le a ⁅b, c⁆
      _ ≤ 2 * ‖a‖ * (2 * ‖b‖ * ‖c‖) := by
            have hNonneg : 0 ≤ 2 * ‖a‖ := by positivity
            exact mul_le_mul_of_nonneg_left (norm_commutator_le b c) hNonneg
      _ = 4 * ‖a‖ * ‖b‖ * ‖c‖ := by ring
  calc
    ∑ i ∈ S_small, ∑ j₁ ∈ S_big, ∑ j₂ ∈ S_big,
        (‖⁅H i, ⁅H j₁, H j₂⁆⁆‖ + ‖⁅H j₁, ⁅H i, H j₂⁆⁆‖ + ‖⁅H j₂, ⁅H j₁, H i⁆⁆‖)
        ≤ ∑ i ∈ S_small, ∑ j₁ ∈ S_big, ∑ j₂ ∈ S_big,
            (12 * ‖H i‖ * ‖H j₁‖ * ‖H j₂‖) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j₁ _ ↦
            Finset.sum_le_sum fun j₂ _ ↦ ?_
          have h1 := hTriple (H i) (H j₁) (H j₂)
          have h2 := hTriple (H j₁) (H i) (H j₂)
          have h3 := hTriple (H j₂) (H j₁) (H i)
          linarith
    _ = 12 * weightSum H S_small * weightSum H S_big ^ 2 := by
          unfold weightSum
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
          ring

/-- **Repaired Eq. (26) first inequality (`main.tex:846-858`)**:
for a disjoint partition `S = S_big ∪ S_small`, `secondOrderCrossSum H S_small S_big` is bounded
by `2 (N(S_small) α_1(S_big) + N(S_big) (α_1(S) - α_1(S_big) - α_1(S_small)))`. -/
theorem secondOrderCrossSum_le_recursive {α R : Type*} [NormedRing R] [DecidableEq α]
    (H : α → R) {S_big S_small : Finset α} (hDisj : Disjoint S_big S_small) :
    secondOrderCrossSum H S_small S_big ≤
      2 * (weightSum H S_small * commutatorScaling H 1 S_big +
        weightSum H S_big *
          (commutatorScaling H 1 (S_big ∪ S_small) -
            commutatorScaling H 1 S_big - commutatorScaling H 1 S_small)) := by
  have hT1 :
      ∑ i ∈ S_small, ∑ j₁ ∈ S_big, ∑ j₂ ∈ S_big, ‖⁅H i, ⁅H j₁, H j₂⁆⁆‖ ≤
        2 * weightSum H S_small * commutatorScaling H 1 S_big := by
    calc
      ∑ i ∈ S_small, ∑ j₁ ∈ S_big, ∑ j₂ ∈ S_big, ‖⁅H i, ⁅H j₁, H j₂⁆⁆‖
          ≤ ∑ i ∈ S_small, ∑ j₁ ∈ S_big, ∑ j₂ ∈ S_big, (2 * ‖H i‖ * ‖⁅H j₁, H j₂⁆‖) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j₁ _ ↦
              Finset.sum_le_sum fun j₂ _ ↦ norm_commutator_le (H i) ⁅H j₁, H j₂⁆
      _ = 2 * weightSum H S_small * commutatorScaling H 1 S_big := by
            rw [commutatorScaling_one_eq_sum]
            unfold weightSum
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  have hT2 :
      ∑ i ∈ S_small, ∑ j₁ ∈ S_big, ∑ j₂ ∈ S_big, ‖⁅H j₁, ⁅H i, H j₂⁆⁆‖ ≤
        2 * weightSum H S_big * (∑ i ∈ S_small, ∑ j₂ ∈ S_big, ‖⁅H i, H j₂⁆‖) := by
    calc
      ∑ i ∈ S_small, ∑ j₁ ∈ S_big, ∑ j₂ ∈ S_big, ‖⁅H j₁, ⁅H i, H j₂⁆⁆‖
          ≤ ∑ i ∈ S_small, ∑ j₁ ∈ S_big, ∑ j₂ ∈ S_big, (2 * ‖H j₁‖ * ‖⁅H i, H j₂⁆‖) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j₁ _ ↦
              Finset.sum_le_sum fun j₂ _ ↦ norm_commutator_le (H j₁) ⁅H i, H j₂⁆
      _ = 2 * weightSum H S_big * (∑ i ∈ S_small, ∑ j₂ ∈ S_big, ‖⁅H i, H j₂⁆‖) := by
            unfold weightSum
            have hSwap :
                ∑ i ∈ S_small, ∑ j₁ ∈ S_big, ∑ j₂ ∈ S_big, (2 * ‖H j₁‖ * ‖⁅H i, H j₂⁆‖) =
                  ∑ j₁ ∈ S_big, (2 * ‖H j₁‖) * (∑ i ∈ S_small, ∑ j₂ ∈ S_big, ‖⁅H i, H j₂⁆‖) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
              simp_rw [← Finset.mul_sum]
            rw [hSwap, ← Finset.sum_mul, ← Finset.mul_sum]
  have hT3 :
      ∑ i ∈ S_small, ∑ j₁ ∈ S_big, ∑ j₂ ∈ S_big, ‖⁅H j₂, ⁅H j₁, H i⁆⁆‖ ≤
        2 * weightSum H S_big * (∑ j₁ ∈ S_big, ∑ i ∈ S_small, ‖⁅H j₁, H i⁆‖) := by
    calc
      ∑ i ∈ S_small, ∑ j₁ ∈ S_big, ∑ j₂ ∈ S_big, ‖⁅H j₂, ⁅H j₁, H i⁆⁆‖
          ≤ ∑ i ∈ S_small, ∑ j₁ ∈ S_big, ∑ j₂ ∈ S_big, (2 * ‖H j₂‖ * ‖⁅H j₁, H i⁆‖) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j₁ _ ↦
              Finset.sum_le_sum fun j₂ _ ↦ norm_commutator_le (H j₂) ⁅H j₁, H i⁆
      _ = 2 * weightSum H S_big * (∑ j₁ ∈ S_big, ∑ i ∈ S_small, ‖⁅H j₁, H i⁆‖) := by
            unfold weightSum
            have hInner : ∀ i ∈ S_small, ∀ j₁ ∈ S_big,
                ∑ j₂ ∈ S_big, (2 * ‖H j₂‖ * ‖⁅H j₁, H i⁆‖) =
                  (2 * ∑ j₂ ∈ S_big, ‖H j₂‖) * ‖⁅H j₁, H i⁆‖ := by
              intro i _ j₁ _
              rw [← Finset.sum_mul, ← Finset.mul_sum]
            calc
              ∑ i ∈ S_small, ∑ j₁ ∈ S_big, ∑ j₂ ∈ S_big, (2 * ‖H j₂‖ * ‖⁅H j₁, H i⁆‖)
                  = ∑ i ∈ S_small, ∑ j₁ ∈ S_big,
                      (2 * ∑ j₂ ∈ S_big, ‖H j₂‖) * ‖⁅H j₁, H i⁆‖ :=
                    Finset.sum_congr rfl fun i hi ↦
                      Finset.sum_congr rfl fun j₁ hj₁ ↦ hInner i hi j₁ hj₁
              _ = ∑ j₁ ∈ S_big, ∑ i ∈ S_small,
                      (2 * ∑ j₂ ∈ S_big, ‖H j₂‖) * ‖⁅H j₁, H i⁆‖ := Finset.sum_comm
              _ = 2 * (∑ j₂ ∈ S_big, ‖H j₂‖) *
                      (∑ j₁ ∈ S_big, ∑ i ∈ S_small, ‖⁅H j₁, H i⁆‖) := by
                    simp_rw [← Finset.mul_sum]
  have hCrossSplit :
      commutatorScaling H 1 (S_big ∪ S_small) -
          commutatorScaling H 1 S_big - commutatorScaling H 1 S_small =
        (∑ i ∈ S_small, ∑ j ∈ S_big, ‖⁅H i, H j⁆‖) +
          (∑ j ∈ S_big, ∑ i ∈ S_small, ‖⁅H j, H i⁆‖) := by
    have hUnion := commutatorScaling_one_union_disjoint H hDisj
    linarith
  have hSumDecomp :
      secondOrderCrossSum H S_small S_big =
        (∑ i ∈ S_small, ∑ j₁ ∈ S_big, ∑ j₂ ∈ S_big, ‖⁅H i, ⁅H j₁, H j₂⁆⁆‖) +
        (∑ i ∈ S_small, ∑ j₁ ∈ S_big, ∑ j₂ ∈ S_big, ‖⁅H j₁, ⁅H i, H j₂⁆⁆‖) +
        (∑ i ∈ S_small, ∑ j₁ ∈ S_big, ∑ j₂ ∈ S_big, ‖⁅H j₂, ⁅H j₁, H i⁆⁆‖) := by
    unfold secondOrderCrossSum
    simp only [Finset.sum_add_distrib]
  rw [hSumDecomp, hCrossSplit]
  linarith

/-- **Repaired Eq. (26) second inequality (`main.tex:859-862`)**:
dropping the nonnegative `-α_1(S_small)` term yields
`secondOrderCrossSum H S_small S_big ≤`
`2 (N(S_small) α_1(S_big) + N(S_big) (α_1(S) - α_1(S_big)))`. -/
theorem secondOrderCrossSum_le_recursive_relaxed {α R : Type*} [NormedRing R] [DecidableEq α]
    (H : α → R) {S_big S_small : Finset α} (hDisj : Disjoint S_big S_small) :
    secondOrderCrossSum H S_small S_big ≤
      2 * (weightSum H S_small * commutatorScaling H 1 S_big +
        weightSum H S_big *
          (commutatorScaling H 1 (S_big ∪ S_small) - commutatorScaling H 1 S_big)) := by
  have h1 := secondOrderCrossSum_le_recursive H hDisj
  have hW : 0 ≤ weightSum H S_big := weightSum_nonneg H S_big
  have hA : 0 ≤ commutatorScaling H 1 S_small := commutatorScaling_nonneg H 1 S_small
  nlinarith

/-- **Dominance of the recursive bound over the crude bound (`main.tex:845`)**:
the repaired Eq. (26) bound is always less than or equal to the repaired Eq. (25) crude bound
`12 N(S_small) N(S_big)^2`. -/
theorem recursive_bound_le_crude_bound {α R : Type*} [NormedRing R] [DecidableEq α]
    (H : α → R) {S_big S_small : Finset α} (hDisj : Disjoint S_big S_small) :
    2 * (weightSum H S_small * commutatorScaling H 1 S_big +
        weightSum H S_big *
          (commutatorScaling H 1 (S_big ∪ S_small) -
            commutatorScaling H 1 S_big - commutatorScaling H 1 S_small)) ≤
      12 * weightSum H S_small * weightSum H S_big ^ 2 := by
  have hA1 : commutatorScaling H 1 S_big ≤ 2 * weightSum H S_big ^ 2 := by
    simpa using commutatorScaling_le_crude_bound H 1 S_big
  have hCross1 :
      ∑ i ∈ S_small, ∑ j ∈ S_big, ‖⁅H i, H j⁆‖ ≤ 2 * weightSum H S_small * weightSum H S_big := by
    calc
      ∑ i ∈ S_small, ∑ j ∈ S_big, ‖⁅H i, H j⁆‖
          ≤ ∑ i ∈ S_small, ∑ j ∈ S_big, (2 * ‖H i‖ * ‖H j‖) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ norm_commutator_le (H i) (H j)
      _ = 2 * weightSum H S_small * weightSum H S_big := by
            unfold weightSum
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  have hCross2 :
      ∑ j ∈ S_big, ∑ i ∈ S_small, ‖⁅H j, H i⁆‖ ≤ 2 * weightSum H S_small * weightSum H S_big := by
    calc
      ∑ j ∈ S_big, ∑ i ∈ S_small, ‖⁅H j, H i⁆‖
          ≤ ∑ j ∈ S_big, ∑ i ∈ S_small, (2 * ‖H j‖ * ‖H i‖) :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ norm_commutator_le (H j) (H i)
      _ = 2 * weightSum H S_small * weightSum H S_big := by
            unfold weightSum
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
            ring
  have hUnion := commutatorScaling_one_union_disjoint H hDisj
  have hWs : 0 ≤ weightSum H S_small := weightSum_nonneg H S_small
  have hWb : 0 ≤ weightSum H S_big := weightSum_nonneg H S_big
  nlinarith

/-- Explicit triple-sum identity for `α_2(S)`. -/
theorem commutatorScaling_two_eq_sum {α R : Type*} [NormedRing R] (H : α → R) (S : Finset α) :
    commutatorScaling H 2 S = ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ‖⁅H a, ⁅H b, H c⁆⁆‖ := by
  unfold commutatorScaling
  let e : (Fin 3 → S) ≃ S × S × S :=
    { toFun := fun f ↦ (f 2, f 1, f 0)
      invFun := fun p ↦ ![p.2.2, p.2.1, p.1]
      left_inv := fun f ↦ by
        ext k
        fin_cases k <;> rfl
      right_inv := fun ⟨a, b, c⟩ ↦ rfl }
  rw [Fintype.sum_equiv e _ (fun p : S × S × S ↦ ‖⁅H p.1.1, ⁅H p.2.1.1, H p.2.2.1⁆⁆‖)
      (fun f ↦ by simp [e]),
    Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_coe_sort S (fun a ↦ ∑ p : S × S, ‖⁅H a, ⁅H p.1.1, H p.2.1⁆⁆‖)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_coe_sort S (fun b ↦ ∑ c : S, ‖⁅H a, ⁅H b, H c.1⁆⁆‖)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  exact Finset.sum_coe_sort S (fun c ↦ ‖⁅H a, ⁅H b, H c⁆⁆‖)

/-- **Full sharpened second-order (`p = 2`) splitting bound** combining Eqs. (24) and (26):
`α_2(S) ≤ α_2(S_big) + 2 (N(S_small) α_1(S_big) + N(S_big)(α_1(S) - α_1(S_big) - α_1(S_small)))`
`+ 12 N(S_big) N(S_small)^2 + 4 N(S_small)^3`. -/
theorem commutatorScaling_two_le_recursive {α R : Type*} [NormedRing R] [DecidableEq α]
    (H : α → R) {S_big S_small : Finset α} (hDisj : Disjoint S_big S_small) :
    commutatorScaling H 2 (S_big ∪ S_small) ≤
      commutatorScaling H 2 S_big +
        2 * (weightSum H S_small * commutatorScaling H 1 S_big +
          weightSum H S_big *
            (commutatorScaling H 1 (S_big ∪ S_small) -
              commutatorScaling H 1 S_big - commutatorScaling H 1 S_small)) +
        12 * weightSum H S_big * weightSum H S_small ^ 2 +
        4 * weightSum H S_small ^ 3 := by
  have hTriple : ∀ a b c : R, ‖⁅a, ⁅b, c⁆⁆‖ ≤ 4 * ‖a‖ * ‖b‖ * ‖c‖ := fun a b c ↦ by
    calc
      ‖⁅a, ⁅b, c⁆⁆‖ ≤ 2 * ‖a‖ * ‖⁅b, c⁆‖ := norm_commutator_le a ⁅b, c⁆
      _ ≤ 2 * ‖a‖ * (2 * ‖b‖ * ‖c‖) := by
            have hNonneg : 0 ≤ 2 * ‖a‖ := by positivity
            exact mul_le_mul_of_nonneg_left (norm_commutator_le b c) hNonneg
      _ = 4 * ‖a‖ * ‖b‖ * ‖c‖ := by ring
  have hBlock : ∀ A B C : Finset α,
      ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ‖⁅H a, ⁅H b, H c⁆⁆‖ ≤
        4 * weightSum H A * weightSum H B * weightSum H C := fun A B C ↦ by
    calc
      ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ‖⁅H a, ⁅H b, H c⁆⁆‖
          ≤ ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, (4 * ‖H a‖ * ‖H b‖ * ‖H c‖) :=
            Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
              Finset.sum_le_sum fun c _ ↦ hTriple (H a) (H b) (H c)
      _ = 4 * weightSum H A * weightSum H B * weightSum H C := by
            unfold weightSum
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  have hExpand :
      commutatorScaling H 2 (S_big ∪ S_small) =
        commutatorScaling H 2 S_big +
        secondOrderCrossSum H S_small S_big +
        (∑ a ∈ S_big, ∑ b ∈ S_small, ∑ c ∈ S_small, ‖⁅H a, ⁅H b, H c⁆⁆‖) +
        (∑ a ∈ S_small, ∑ b ∈ S_big, ∑ c ∈ S_small, ‖⁅H a, ⁅H b, H c⁆⁆‖) +
        (∑ a ∈ S_small, ∑ b ∈ S_small, ∑ c ∈ S_big, ‖⁅H a, ⁅H b, H c⁆⁆‖) +
        (∑ a ∈ S_small, ∑ b ∈ S_small, ∑ c ∈ S_small, ‖⁅H a, ⁅H b, H c⁆⁆‖) := by
    rw [commutatorScaling_two_eq_sum, commutatorScaling_two_eq_sum]
    have hDecomp : ∀ A B : Finset α, Disjoint A B →
        ∑ a ∈ A ∪ B, ∑ b ∈ A ∪ B, ∑ c ∈ A ∪ B, ‖⁅H a, ⁅H b, H c⁆⁆‖ =
          (∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, ‖⁅H a, ⁅H b, H c⁆⁆‖) +
          (∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ B, ‖⁅H a, ⁅H b, H c⁆⁆‖) +
          (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ A, ‖⁅H a, ⁅H b, H c⁆⁆‖) +
          (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ B, ‖⁅H a, ⁅H b, H c⁆⁆‖) +
          (∑ a ∈ B, ∑ b ∈ A, ∑ c ∈ A, ‖⁅H a, ⁅H b, H c⁆⁆‖) +
          (∑ a ∈ B, ∑ b ∈ A, ∑ c ∈ B, ‖⁅H a, ⁅H b, H c⁆⁆‖) +
          (∑ a ∈ B, ∑ b ∈ B, ∑ c ∈ A, ‖⁅H a, ⁅H b, H c⁆⁆‖) +
          (∑ a ∈ B, ∑ b ∈ B, ∑ c ∈ B, ‖⁅H a, ⁅H b, H c⁆⁆‖) := by
      intro A B hAB
      simp only [Finset.sum_union hAB, Finset.sum_add_distrib]
      ring
    rw [hDecomp S_big S_small hDisj]
    have hCross1 :
        ∑ a ∈ S_big, ∑ b ∈ S_big, ∑ c ∈ S_small, ‖⁅H a, ⁅H b, H c⁆⁆‖ =
          ∑ i ∈ S_small, ∑ j₁ ∈ S_big, ∑ j₂ ∈ S_big, ‖⁅H j₂, ⁅H j₁, H i⁆⁆‖ := by
      rw [Finset.sum_comm]
      trans ∑ j₁ ∈ S_big, ∑ i ∈ S_small, ∑ j₂ ∈ S_big, ‖⁅H j₂, ⁅H j₁, H i⁆⁆‖
      · refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_comm
      · exact Finset.sum_comm
    have hCross2 :
        ∑ a ∈ S_big, ∑ b ∈ S_small, ∑ c ∈ S_big, ‖⁅H a, ⁅H b, H c⁆⁆‖ =
          ∑ i ∈ S_small, ∑ j₁ ∈ S_big, ∑ j₂ ∈ S_big, ‖⁅H j₁, ⁅H i, H j₂⁆⁆‖ := by
      exact Finset.sum_comm
    unfold secondOrderCrossSum
    simp only [Finset.sum_add_distrib]
    rw [hCross1, hCross2]
    ring
  have hRec := secondOrderCrossSum_le_recursive H hDisj
  have hBSS := hBlock S_big S_small S_small
  have hSBS := hBlock S_small S_big S_small
  have hSSB := hBlock S_small S_small S_big
  have hSSS := hBlock S_small S_small S_small
  linarith

/-! ### Explicit counterexamples to the literal inequalities in Eqs. (21), (24), (25), (26) -/

private lemma l2_opNorm_comm_weighted_single {w₁ w₂ : WeightedPauliString Unit}
    (hAnti : w₁.xBits ⬝ᵥ w₂.zBits + w₁.zBits ⬝ᵥ w₂.xBits = true) :
    ‖⁅w₁.toMatrix, w₂.toMatrix⁆‖ = 2 * |w₁.coeff| * |w₂.coeff| := by
  let P : Fin 2 → WeightedPauliString Unit := ![w₂, w₁]
  have hAntiMat : (P 0).toMatrix * (P 1).toMatrix = -((P 1).toMatrix * (P 0).toMatrix) := by
    have hComm := (P 0).mul_comm_symplectic (P 1)
    have hSymp : (P 0).xBits ⬝ᵥ (P 1).zBits + (P 0).zBits ⬝ᵥ (P 1).xBits = true := by
      simpa [P, dotProduct_comm, add_comm] using hAnti
    rw [hSymp, Cslib.BitString.signVal_true, Complex.ofReal_neg, Complex.ofReal_one,
      neg_one_smul] at hComm
    exact hComm
  have hAll : AllOddAntiComm (fun k ↦ (P k).toMatrix) := by
    rw [allOddAntiComm_iff]
    intro i hi
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at hi ⊢
    · omega
    · rw [antiCommCount_eq_ncard]
      have hSet : {j : Fin 2 | j < 1 ∧ (P j).toMatrix * (P 1).toMatrix =
          -((P 1).toMatrix * (P j).toMatrix)} = {0} := by
        ext j
        fin_cases j
        · simp [hAntiMat]
        · simp
      rw [hSet, Set.ncard_singleton]
  have hNorm := l2_opNorm_nestedCommutator_weightedPauliString_of_allOdd P hAll
  simpa [P, Fin.prod_univ_two, mul_assoc, mul_comm, mul_left_comm] using hNorm

private lemma l2_opNorm_comm_self {R : Type*} [NormedRing R] (A : R) : ‖⁅A, A⁆‖ = 0 := by
  rw [Ring.lie_def, sub_self, norm_zero]

/-- **Counterexample to literal Eq. (21) (`\label{eq:crude_bound}`, `main.tex:603`)**:
for `p = 1` on the three unit-weight single-qubit Pauli operators `{σ^x, σ^y, σ^z}`,
`α_1(S) = 12` whereas `N(S)^2 = 9`, disproving `α_1(S) ≤ N(S)^2`. -/
theorem crude_bound_literal_false :
    let w : Fin 3 → WeightedPauliString Unit :=
      ![⟨1, fun _ ↦ true, fun _ ↦ false⟩,
        ⟨1, fun _ ↦ true, fun _ ↦ true⟩,
        ⟨1, fun _ ↦ false, fun _ ↦ true⟩]
    let H : Fin 3 → Matrix (Unit → Bool) (Unit → Bool) ℂ := fun i ↦ (w i).toMatrix
    commutatorScaling H 1 Finset.univ = 12 ∧
      weightSum H Finset.univ ^ 2 = 9 ∧
      ¬ (commutatorScaling H 1 Finset.univ ≤ weightSum H Finset.univ ^ 2) := by
  intro w H
  have hNorm : ∀ i j : Fin 3, i ≠ j → ‖⁅H i, H j⁆‖ = 2 := by
    intro i j hij
    have hSymp : (w i).xBits ⬝ᵥ (w j).zBits + (w i).zBits ⬝ᵥ (w j).xBits = true := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
    have h := l2_opNorm_comm_weighted_single hSymp
    rw [show H i = (w i).toMatrix from rfl, show H j = (w j).toMatrix from rfl, h]
    fin_cases i <;> fin_cases j <;> norm_num [w]
  have hAlpha : commutatorScaling H 1 Finset.univ = 12 := by
    rw [commutatorScaling_one_eq_sum]
    simp only [Fin.sum_univ_three]
    rw [l2_opNorm_comm_self, l2_opNorm_comm_self, l2_opNorm_comm_self,
      hNorm 0 1 (by decide), hNorm 0 2 (by decide), hNorm 1 0 (by decide),
      hNorm 1 2 (by decide), hNorm 2 0 (by decide), hNorm 2 1 (by decide)]
    norm_num
  have hWeight : weightSum H Finset.univ ^ 2 = 9 := by
    rw [weightSum_weightedPauliString]
    simp [Fin.sum_univ_three, w]
    norm_num
  exact ⟨hAlpha, hWeight, by linarith⟩

/-- **Counterexample to literal Eq. (24) (`\label{eq:first_approx}`, `main.tex:818-821`)**:
for `p = 1` on `H = {2 σ^x, 1 σ^y}` split at threshold `tol = 3 / 2` (`S_big = {0}`,
`S_small = {1}`), `α_1(S) = 8` whereas the literal upper bound evaluates to
`α_1(S_big) + 2 N(S_big) N(S_small) + N(S_small)^2 = 5 < 8`. -/
theorem splitting_upper_bound_literal_false :
    let w : Fin 2 → WeightedPauliString Unit :=
      ![⟨2, fun _ ↦ true, fun _ ↦ false⟩,
        ⟨1, fun _ ↦ true, fun _ ↦ true⟩]
    let H : Fin 2 → Matrix (Unit → Bool) (Unit → Bool) ℂ := fun i ↦ (w i).toMatrix
    let tol : ℝ := 3 / 2
    let S_big : Finset (Fin 2) := Finset.univ.filter fun i ↦ tol < ‖H i‖
    let S_small : Finset (Fin 2) := Finset.univ.filter fun i ↦ ‖H i‖ ≤ tol
    S_big = {0} ∧ S_small = {1} ∧
      commutatorScaling H 1 Finset.univ = 8 ∧
      commutatorScaling H 1 S_big +
          2 * weightSum H S_big * weightSum H S_small + weightSum H S_small ^ 2 = 5 ∧
      ¬ (commutatorScaling H 1 Finset.univ ≤
          commutatorScaling H 1 S_big +
            2 * weightSum H S_big * weightSum H S_small + weightSum H S_small ^ 2) := by
  intro w H tol S_big S_small
  have hN0 : ‖H 0‖ = 2 := by simp [H, w]
  have hN1 : ‖H 1‖ = 1 := by simp [H, w]
  have hBig : S_big = {0} := by
    ext i
    fin_cases i <;> simp [S_big, tol, hN0, hN1] <;> norm_num
  have hSmall : S_small = {1} := by
    ext i
    fin_cases i <;> simp [S_small, tol, hN0, hN1] <;> norm_num
  have hComm01 : ‖⁅H 0, H 1⁆‖ = 4 := by
    have hSymp : (w 0).xBits ⬝ᵥ (w 1).zBits + (w 0).zBits ⬝ᵥ (w 1).xBits = true := by decide
    have h := l2_opNorm_comm_weighted_single hSymp
    rw [show H 0 = (w 0).toMatrix from rfl, show H 1 = (w 1).toMatrix from rfl, h]
    norm_num [w]
  have hComm10 : ‖⁅H 1, H 0⁆‖ = 4 := by
    have hSymp : (w 1).xBits ⬝ᵥ (w 0).zBits + (w 1).zBits ⬝ᵥ (w 0).xBits = true := by decide
    have h := l2_opNorm_comm_weighted_single hSymp
    rw [show H 0 = (w 0).toMatrix from rfl, show H 1 = (w 1).toMatrix from rfl, h]
    norm_num [w]
  have hAlpha : commutatorScaling H 1 Finset.univ = 8 := by
    rw [commutatorScaling_one_eq_sum]
    simp only [Fin.sum_univ_two]
    rw [l2_opNorm_comm_self, l2_opNorm_comm_self, hComm01, hComm10]
    norm_num
  have hAlphaBig : commutatorScaling H 1 S_big = 0 := by
    rw [commutatorScaling_one_eq_sum, hBig]
    simp [l2_opNorm_comm_self]
  have hWBig : weightSum H S_big = 2 := by
    rw [hBig, weightSum, Finset.sum_singleton, hN0]
  have hWSmall : weightSum H S_small = 1 := by
    rw [hSmall, weightSum, Finset.sum_singleton, hN1]
  have hRHS :
      commutatorScaling H 1 S_big +
          2 * weightSum H S_big * weightSum H S_small + weightSum H S_small ^ 2 = 5 := by
    rw [hAlphaBig, hWBig, hWSmall]
    norm_num
  exact ⟨hBig, hSmall, hAlpha, hRHS, by linarith⟩

/-- **Counterexample to literal Eqs. (25) and (26) (`main.tex:830-863`) and exact sharpness of
repaired Eq. (26)**:
for `H = {2 σ^x, 1 σ^y}` split at threshold `tol = 3 / 2` (`S_big = {0}`, `S_small = {1}`),
`secondOrderCrossSum H S_small S_big = 32`, violating both the literal Eq. (25) bound `12` and
the literal Eq. (26) bound `16`, while attaining exact equality with the repaired Eq. (26) bound
`2 * 16 = 32`. -/
theorem secondOrderCrossSum_bounds_literal_false_and_sharp :
    let w : Fin 2 → WeightedPauliString Unit :=
      ![⟨2, fun _ ↦ true, fun _ ↦ false⟩,
        ⟨1, fun _ ↦ true, fun _ ↦ true⟩]
    let H : Fin 2 → Matrix (Unit → Bool) (Unit → Bool) ℂ := fun i ↦ (w i).toMatrix
    let tol : ℝ := 3 / 2
    let S_big : Finset (Fin 2) := Finset.univ.filter fun i ↦ tol < ‖H i‖
    let S_small : Finset (Fin 2) := Finset.univ.filter fun i ↦ ‖H i‖ ≤ tol
    secondOrderCrossSum H S_small S_big = 32 ∧
      3 * weightSum H S_small * weightSum H S_big ^ 2 = 12 ∧
      weightSum H S_small * commutatorScaling H 1 S_big +
          weightSum H S_big *
            (commutatorScaling H 1 Finset.univ -
              commutatorScaling H 1 S_big - commutatorScaling H 1 S_small) = 16 ∧
      ¬ (secondOrderCrossSum H S_small S_big ≤
          3 * weightSum H S_small * weightSum H S_big ^ 2) ∧
      ¬ (secondOrderCrossSum H S_small S_big ≤
          weightSum H S_small * commutatorScaling H 1 S_big +
            weightSum H S_big *
              (commutatorScaling H 1 Finset.univ - commutatorScaling H 1 S_big)) ∧
      secondOrderCrossSum H S_small S_big =
        2 * (weightSum H S_small * commutatorScaling H 1 S_big +
          weightSum H S_big *
            (commutatorScaling H 1 Finset.univ -
              commutatorScaling H 1 S_big - commutatorScaling H 1 S_small)) := by
  intro w H tol S_big S_small
  have hN0 : ‖H 0‖ = 2 := by simp [H, w]
  have hN1 : ‖H 1‖ = 1 := by simp [H, w]
  have hBig : S_big = {0} := by
    ext i
    fin_cases i <;> simp [S_big, tol, hN0, hN1] <;> norm_num
  have hSmall : S_small = {1} := by
    ext i
    fin_cases i <;> simp [S_small, tol, hN0, hN1] <;> norm_num
  have hComm01 : ‖⁅H 0, H 1⁆‖ = 4 := by
    have hSymp : (w 0).xBits ⬝ᵥ (w 1).zBits + (w 0).zBits ⬝ᵥ (w 1).xBits = true := by decide
    have h := l2_opNorm_comm_weighted_single hSymp
    rw [show H 0 = (w 0).toMatrix from rfl, show H 1 = (w 1).toMatrix from rfl, h]
    norm_num [w]
  have hComm10 : ‖⁅H 1, H 0⁆‖ = 4 := by
    have hSymp : (w 1).xBits ⬝ᵥ (w 0).zBits + (w 1).zBits ⬝ᵥ (w 0).xBits = true := by decide
    have h := l2_opNorm_comm_weighted_single hSymp
    rw [show H 0 = (w 0).toMatrix from rfl, show H 1 = (w 1).toMatrix from rfl, h]
    norm_num [w]
  have hAnti01 : H 0 * H 1 = -(H 1 * H 0) := by
    have hComm := (w 0).mul_comm_symplectic (w 1)
    have hSymp : (w 0).xBits ⬝ᵥ (w 1).zBits + (w 0).zBits ⬝ᵥ (w 1).xBits = true := by decide
    rw [hSymp, Cslib.BitString.signVal_true, Complex.ofReal_neg, Complex.ofReal_one,
      neg_one_smul] at hComm
    exact hComm
  have hAnti10 : H 1 * H 0 = -(H 0 * H 1) := by
    have hComm := (w 1).mul_comm_symplectic (w 0)
    have hSymp : (w 1).xBits ⬝ᵥ (w 0).zBits + (w 1).zBits ⬝ᵥ (w 0).xBits = true := by decide
    rw [hSymp, Cslib.BitString.signVal_true, Complex.ofReal_neg, Complex.ofReal_one,
      neg_one_smul] at hComm
    exact hComm
  have hComm00 : H 0 * H 0 ≠ -(H 0 * H 0) := by
    intro hEq
    have hSymp : (w 0).xBits ⬝ᵥ (w 0).zBits + (w 0).zBits ⬝ᵥ (w 0).xBits = false := by decide
    have hTrue := (WeightedPauliString.anticomm_iff (w₁ := w 0) (w₂ := w 0)
      (by norm_num [w]) (by norm_num [w])).mp hEq
    rw [hSymp] at hTrue
    exact Bool.noConfusion hTrue
  have hNested1 : ‖⁅H 0, ⁅H 1, H 0⁆⁆‖ = 16 := by
    let P : Fin 3 → WeightedPauliString Unit := ![w 0, w 1, w 0]
    have hAll : AllOddAntiComm (fun k ↦ (P k).toMatrix) := by
      rw [allOddAntiComm_iff]
      intro i hi
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hi ⊢
      · omega
      · rw [antiCommCount_eq_ncard]
        have hSet : {j : Fin 3 | j < 1 ∧ (P j).toMatrix * (P 1).toMatrix =
            -((P 1).toMatrix * (P j).toMatrix)} = {0} := by
          ext j
          fin_cases j <;> simp [P, H, hAnti01]
        rw [hSet, Set.ncard_singleton]
      · rw [antiCommCount_eq_ncard]
        have hSet : {j : Fin 3 | j < 2 ∧ (P j).toMatrix * (P 2).toMatrix =
            -((P 2).toMatrix * (P j).toMatrix)} = {1} := by
          ext j
          fin_cases j
          · simp [P, H, hComm00]
          · simp [P, H, hAnti10]
          · simp
        rw [hSet, Set.ncard_singleton]
    have hNorm := l2_opNorm_nestedCommutator_weightedPauliString_of_allOdd P hAll
    have hEq : ‖⁅H 0, ⁅H 1, H 0⁆⁆‖ = (2 : ℝ) ^ 2 * ∏ k : Fin 3, |(P k).coeff| := by
      simpa [P, H] using hNorm
    rw [hEq, Fin.prod_univ_three]
    norm_num [P, w]
  have hNested2 : ‖⁅H 0, ⁅H 0, H 1⁆⁆‖ = 16 := by
    let P : Fin 3 → WeightedPauliString Unit := ![w 1, w 0, w 0]
    have hAll : AllOddAntiComm (fun k ↦ (P k).toMatrix) := by
      rw [allOddAntiComm_iff]
      intro i hi
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hi ⊢
      · omega
      · rw [antiCommCount_eq_ncard]
        have hSet : {j : Fin 3 | j < 1 ∧ (P j).toMatrix * (P 1).toMatrix =
            -((P 1).toMatrix * (P j).toMatrix)} = {0} := by
          ext j
          fin_cases j <;> simp [P, H, hAnti10]
        rw [hSet, Set.ncard_singleton]
      · rw [antiCommCount_eq_ncard]
        have hSet : {j : Fin 3 | j < 2 ∧ (P j).toMatrix * (P 2).toMatrix =
            -((P 2).toMatrix * (P j).toMatrix)} = {0} := by
          ext j
          fin_cases j
          · simp [P, H, hAnti10]
          · simp [P, H, hComm00]
          · simp
        rw [hSet, Set.ncard_singleton]
    have hNorm := l2_opNorm_nestedCommutator_weightedPauliString_of_allOdd P hAll
    have hEq : ‖⁅H 0, ⁅H 0, H 1⁆⁆‖ = (2 : ℝ) ^ 2 * ∏ k : Fin 3, |(P k).coeff| := by
      simpa [P, H] using hNorm
    rw [hEq, Fin.prod_univ_three]
    norm_num [P, w]
  have hNested0 : ‖⁅H 1, ⁅H 0, H 0⁆⁆‖ = 0 := by
    rw [Ring.lie_def (H 0) (H 0), sub_self, Ring.lie_def, mul_zero, zero_mul, sub_zero, norm_zero]
  have hCross : secondOrderCrossSum H S_small S_big = 32 := by
    unfold secondOrderCrossSum
    rw [hSmall, hBig]
    simp only [Finset.sum_singleton, hNested0, hNested1, hNested2]
    norm_num
  have hAlpha : commutatorScaling H 1 Finset.univ = 8 := by
    rw [commutatorScaling_one_eq_sum]
    simp only [Fin.sum_univ_two, l2_opNorm_comm_self, hComm01, hComm10]
    norm_num
  have hAlphaBig : commutatorScaling H 1 S_big = 0 := by
    rw [commutatorScaling_one_eq_sum, hBig]
    simp [l2_opNorm_comm_self]
  have hAlphaSmall : commutatorScaling H 1 S_small = 0 := by
    rw [commutatorScaling_one_eq_sum, hSmall]
    simp [l2_opNorm_comm_self]
  have hWBig : weightSum H S_big = 2 := by
    rw [hBig, weightSum, Finset.sum_singleton, hN0]
  have hWSmall : weightSum H S_small = 1 := by
    rw [hSmall, weightSum, Finset.sum_singleton, hN1]
  refine ⟨hCross, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hWSmall, hWBig]; norm_num
  · rw [hWSmall, hWBig, hAlpha, hAlphaBig, hAlphaSmall]; norm_num
  · rw [hCross, hWSmall, hWBig]; norm_num
  · rw [hCross, hWSmall, hWBig, hAlpha, hAlphaBig]; norm_num
  · rw [hCross, hWSmall, hWBig, hAlpha, hAlphaBig, hAlphaSmall]; norm_num

end Papers.arxiv_2311_03719
