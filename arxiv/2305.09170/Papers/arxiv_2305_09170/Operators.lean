module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki,
"Multivariate Hahn polynomials and difference equations", arXiv:2305.09170 (v3),
https://arxiv.org/abs/2305.09170. Original paper copyright (c) 2023-2025 Ryu Sasaki,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Algebra.MvPolynomial.Taylor
public import Mathlib.Basic.Real.Basic

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
import Mathlib.Algebra.MvPolynomial.CommRing
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Multivariate Hahn Difference Operators on the Simplex Lattice

This module formalizes the compact simplex lattice `X = {x ∈ ℕ^n | ∑ i, x i ≤ N}`, the real
polynomial spaces `V_M(x)` of total degree at most `M`, the coordinate shift automorphisms and
subset auxiliary operators, and the multivariate Hahn difference operators `H̃_T`, `H̃_0`, and
`H̃_i`:

1. **Simplex lattice and polynomial spaces**: `simplexLattice`, `SimplexLattice`, cardinality
   `(N + n).choose n`, monomial-span characterization of
   `MvPolynomial.restrictTotalDegree (Fin n) ℝ M`, degree monotonicity, and dimension equality
   `Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin n) ℝ N) =`
   `Fintype.card (SimplexLattice n N)`.
2. **Coordinate shift automorphisms and subset operators**: unit shifts `coordShiftPos`,
   `coordShiftNeg`, pairwise exchange shifts `coordShiftExch`, total coordinate sum
   `totalCoordPoly`, and subset operators `subsetCoordPoly`, `subsetForwardOp`, `subsetBackwardOp`,
   and `subsetExchangeOp`.
3. **Multivariate Hahn difference operators**: birth and death rate polynomials `hahnBirthPoly` and
   `hahnDeathPoly`, the birth-death difference operator `hahnBirthDeathDiffOp` together with its
   factored representation, the nested exchange operators `hahnMinorDiffOp`, the unified family
   `hahnDiffOpFamily`, and the total difference operator `hahnTotalDiffOp`.

## Main declarations

* Simplex lattice & polynomial space: `Papers.arxiv_2305_09170.simplexLattice`,
  `Papers.arxiv_2305_09170.mem_simplexLattice`, `Papers.arxiv_2305_09170.SimplexLattice`,
  `Papers.arxiv_2305_09170.card_simplexLattice`,
  `Papers.arxiv_2305_09170.card_simplexLattice_type`,
  `Papers.arxiv_2305_09170.restrictTotalDegree_eq_span_monomial`,
  `Papers.arxiv_2305_09170.restrictTotalDegree_mono_fin`,
  `Papers.arxiv_2305_09170.finrank_restrictTotalDegree_eq_card_simplexLattice`.
* Shifts & subset operators: `Papers.arxiv_2305_09170.totalCoordPoly`,
  `Papers.arxiv_2305_09170.coordShiftPos`, `Papers.arxiv_2305_09170.coordShiftNeg`,
  `Papers.arxiv_2305_09170.coordShiftExch`, `Papers.arxiv_2305_09170.subsetCoordPoly`,
  `Papers.arxiv_2305_09170.subsetForwardOp`, `Papers.arxiv_2305_09170.subsetBackwardOp`,
  `Papers.arxiv_2305_09170.subsetExchangeOp`.
* Hahn difference operators: `Papers.arxiv_2305_09170.hahnBirthPoly`,
  `Papers.arxiv_2305_09170.hahnDeathPoly`, `Papers.arxiv_2305_09170.hahnBirthDeathDiffOp`,
  `Papers.arxiv_2305_09170.hahnBirthDeathDiffOp_apply_factored`,
  `Papers.arxiv_2305_09170.hahnMinorDiffOp`, `Papers.arxiv_2305_09170.hahnDiffOpFamily`,
  `Papers.arxiv_2305_09170.hahnTotalDiffOp`,
  `Papers.arxiv_2305_09170.hahnTotalDiffOp_apply_expanded`.

## Source correspondence

* Ryu Sasaki, "Multivariate Hahn polynomials and difference equations", arXiv:2305.09170v3:
  * `\label{sec:Problem}`, `\label{XKdef}`: `Papers.arxiv_2305_09170.simplexLattice`,
    `Papers.arxiv_2305_09170.SimplexLattice`, `Papers.arxiv_2305_09170.card_simplexLattice`
  * `\label{VNdef}`: `Papers.arxiv_2305_09170.restrictTotalDegree_eq_span_monomial`,
    `Papers.arxiv_2305_09170.restrictTotalDegree_mono_fin`,
    `Papers.arxiv_2305_09170.finrank_restrictTotalDegree_eq_card_simplexLattice`
  * `\label{sec:difop}`, `\label{def:Ht}`: `Papers.arxiv_2305_09170.hahnTotalDiffOp`,
    `Papers.arxiv_2305_09170.hahnTotalDiffOp_apply_expanded`
  * `\label{def:Ht0}`,
    `\label{Ht1def}`: `Papers.arxiv_2305_09170.hahnBirthPoly`,
    `Papers.arxiv_2305_09170.hahnDeathPoly`, `Papers.arxiv_2305_09170.hahnBirthDeathDiffOp`,
    `Papers.arxiv_2305_09170.hahnBirthDeathDiffOp_apply_factored`,
    `Papers.arxiv_2305_09170.hahnMinorDiffOp`
  * `\label{def:Hti}`, `\label{Htidef}`: `Papers.arxiv_2305_09170.hahnMinorDiffOp`,
    `Papers.arxiv_2305_09170.hahnDiffOpFamily`.
-/

@[expose] public section

namespace Papers.arxiv_2305_09170

open MvPolynomial

/-! ### Section 1: Compact Simplex Lattice and Polynomial Spaces -/

section SimplexLattice

/-- The compact `n`-dimensional simplex lattice `{x : Fin n → ℕ | ∑ i, x i ≤ N}` as a finset. -/
def simplexLattice (n N : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (N + 1)).filter (fun x ↦ ∑ i, x i ≤ N)

theorem simplexLattice_def (n N : ℕ) :
    simplexLattice n N =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.range (N + 1)).filter (fun x ↦ ∑ i, x i ≤ N) := rfl

/-- Membership in `simplexLattice n N` is equivalent to `∑ i, x i ≤ N`. -/
@[simp, grind =]
theorem mem_simplexLattice {n N : ℕ} {x : Fin n → ℕ} :
    x ∈ simplexLattice n N ↔ ∑ i, x i ≤ N := by
  simp only [simplexLattice_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, and_iff_right_iff_imp]
  intro hsum i
  exact (Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hsum

/-- The origin `0 : Fin n → ℕ` belongs to `simplexLattice n N`. -/
theorem zero_mem_simplexLattice (n N : ℕ) : (0 : Fin n → ℕ) ∈ simplexLattice n N := by
  simp [mem_simplexLattice]

/-- Every coordinate of a point in `simplexLattice n N` is bounded above by `N`. -/
theorem coord_le_of_mem_simplexLattice {n N : ℕ} {x : Fin n → ℕ}
    (hx : x ∈ simplexLattice n N) (i : Fin n) : x i ≤ N :=
  (Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
    (mem_simplexLattice.mp hx)

/-- The subtype of lattice points in the `n`-dimensional simplex of side `N`. -/
abbrev SimplexLattice (n N : ℕ) : Type := { x : Fin n → ℕ // x ∈ simplexLattice n N }

/-- The cardinality of the simplex lattice `simplexLattice n N` is `(N + n).choose n`. -/
theorem card_simplexLattice (n N : ℕ) : (simplexLattice n N).card = (N + n).choose n := by
  have heq : simplexLattice n N = Polynomial.Chebyshev.boundedDegreeMultiIndices n N := by
    ext x; simp [mem_simplexLattice, Polynomial.Chebyshev.mem_boundedDegreeMultiIndices_iff]
  rw [heq, Polynomial.Chebyshev.card_boundedDegreeMultiIndices]

/-- The `Fintype` cardinality of `SimplexLattice n N` is `(N + n).choose n`. -/
theorem card_simplexLattice_type (n N : ℕ) :
    Fintype.card (SimplexLattice n N) = (N + n).choose n := by
  rw [Fintype.card_coe, card_simplexLattice]

/-- Real multivariate polynomials of total degree at most `M` in `n` variables form the linear span
of all monomials `∏ i, X i ^ m i` indexed by multi-indices `m ∈ simplexLattice n M`. -/
theorem restrictTotalDegree_eq_span_monomial (n M : ℕ) :
    restrictTotalDegree (Fin n) ℝ M =
      Submodule.span ℝ
        { p : MvPolynomial (Fin n) ℝ |
          ∃ m : Fin n → ℕ, m ∈ simplexLattice n M ∧ p = ∏ i : Fin n, X i ^ m i } := by
  apply le_antisymm
  · intro p hp
    have hpdeg : p.totalDegree ≤ M := (mem_restrictTotalDegree (Fin n) M p).mp hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun d hd ↦ ?_
    have hdm : (fun i : Fin n ↦ d i) ∈ simplexLattice n M := by
      rw [mem_simplexLattice]
      simpa [Finsupp.sum_fintype] using (le_totalDegree hd).trans hpdeg
    have hmon : monomial d (p.coeff d) = p.coeff d • ∏ i : Fin n, X i ^ d i := by
      rw [monomial_eq, smul_eq_C_mul, Finsupp.prod_fintype _ _ (by simp)]
    rw [hmon]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun i ↦ d i, hdm, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro p ⟨m, hm, rfl⟩
    rw [SetLike.mem_coe, mem_restrictTotalDegree]
    refine (totalDegree_finsetProd Finset.univ _).trans ?_
    exact (Finset.sum_le_sum fun i _ ↦ by simp [totalDegree_X_pow]).trans (mem_simplexLattice.mp hm)

/-- Degree monotonicity for the bounded-degree polynomial subspaces on `Fin n`. -/
theorem restrictTotalDegree_mono_fin {n M N : ℕ} (hMN : M ≤ N) :
    restrictTotalDegree (Fin n) ℝ M ≤ restrictTotalDegree (Fin n) ℝ N := fun _ hp ↦
  (mem_restrictTotalDegree _ _ _).mpr (((mem_restrictTotalDegree _ _ _).mp hp).trans hMN)

/-- The dimension of `restrictTotalDegree (Fin n) ℝ N` equals the number of points in
`SimplexLattice n N`. -/
theorem finrank_restrictTotalDegree_eq_card_simplexLattice (n N : ℕ) :
    Module.finrank ℝ (restrictTotalDegree (Fin n) ℝ N) = Fintype.card (SimplexLattice n N) := by
  rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin, card_simplexLattice_type]

end SimplexLattice

/-! ### Section 2: Coordinate Shift Automorphisms and Subset Operators -/

section ShiftsAndSubsets

/-- The total coordinate polynomial `∑ r : Fin n, X r`. -/
noncomputable def totalCoordPoly (n : ℕ) : MvPolynomial (Fin n) ℝ := ∑ r : Fin n, X r

theorem totalCoordPoly_def (n : ℕ) :
    totalCoordPoly n = ∑ r : Fin n, (X r : MvPolynomial (Fin n) ℝ) := rfl

@[simp, grind =]
theorem eval_totalCoordPoly (n : ℕ) (x : Fin n → ℝ) :
    eval x (totalCoordPoly n) = ∑ r : Fin n, x r := by simp [totalCoordPoly_def]

/-- The forward unit coordinate shift `ℝ`-algebra automorphism `e^{∂_j}` sending
`p(x) ↦ p(x + e_j)`. -/
noncomputable def coordShiftPos {n : ℕ} (j : Fin n) :
    MvPolynomial (Fin n) ℝ ≃ₐ[ℝ] MvPolynomial (Fin n) ℝ := taylorAlgEquiv (Pi.single j 1)

theorem coordShiftPos_def {n : ℕ} (j : Fin n) :
    coordShiftPos j = taylorAlgEquiv (Pi.single (M := fun _ ↦ ℝ) j 1) := rfl

/-- The backward unit coordinate shift `ℝ`-algebra automorphism `e^{-∂_j}` sending
`p(x) ↦ p(x - e_j)`. -/
noncomputable def coordShiftNeg {n : ℕ} (j : Fin n) :
    MvPolynomial (Fin n) ℝ ≃ₐ[ℝ] MvPolynomial (Fin n) ℝ := taylorAlgEquiv (Pi.single j (-1))

theorem coordShiftNeg_def {n : ℕ} (j : Fin n) :
    coordShiftNeg j = taylorAlgEquiv (Pi.single (M := fun _ ↦ ℝ) j (-1)) := rfl

/-- The pairwise coordinate exchange shift `ℝ`-algebra automorphism `e^{-∂_j + ∂_k}` sending
`p(x) ↦ p(x - e_j + e_k)`. -/
noncomputable def coordShiftExch {n : ℕ} (j k : Fin n) :
    MvPolynomial (Fin n) ℝ ≃ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  taylorAlgEquiv (Pi.single k 1 - Pi.single j 1)

theorem coordShiftExch_def {n : ℕ} (j k : Fin n) :
    coordShiftExch j k =
      taylorAlgEquiv (Pi.single (M := fun _ ↦ ℝ) k 1 - Pi.single (M := fun _ ↦ ℝ) j 1) := rfl

@[simp, grind =]
theorem eval_coordShiftPos {n : ℕ} (j : Fin n) (x : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    eval x (coordShiftPos j p) = eval (x + Pi.single j 1) p := by simp [coordShiftPos_def]

@[simp, grind =]
theorem eval_coordShiftNeg {n : ℕ} (j : Fin n) (x : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    eval x (coordShiftNeg j p) = eval (x - Pi.single j 1) p := by
  have hsub : x + Pi.single (M := fun _ ↦ ℝ) j (-1) = x - Pi.single j 1 := by
    rw [Pi.single_neg, sub_eq_add_neg]
  simp [coordShiftNeg_def, hsub]

@[simp, grind =]
theorem eval_coordShiftExch {n : ℕ} (j k : Fin n) (x : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    eval x (coordShiftExch j k p) = eval (x - Pi.single j 1 + Pi.single k 1) p := by
  have hshift :
      x + (Pi.single (M := fun _ ↦ ℝ) k 1 - Pi.single j 1) =
        x - Pi.single j 1 + Pi.single k 1 := by abel
  simp [coordShiftExch_def, hshift]

@[simp, grind =]
theorem coordShiftPos_X {n : ℕ} (j r : Fin n) :
    coordShiftPos j (X r : MvPolynomial (Fin n) ℝ) =
      X r + C (Pi.single (M := fun _ ↦ ℝ) j 1 r) := by simp [coordShiftPos_def]

@[simp, grind =]
theorem coordShiftNeg_X {n : ℕ} (j r : Fin n) :
    coordShiftNeg j (X r : MvPolynomial (Fin n) ℝ) =
      X r + C (Pi.single (M := fun _ ↦ ℝ) j (-1) r) := by simp [coordShiftNeg_def]

@[simp, grind =]
theorem coordShiftExch_X {n : ℕ} (j k r : Fin n) :
    coordShiftExch j k (X r : MvPolynomial (Fin n) ℝ) =
      X r + C (Pi.single (M := fun _ ↦ ℝ) k 1 r - Pi.single (M := fun _ ↦ ℝ) j 1 r) := by
  simp [coordShiftExch_def]

@[simp]
theorem coordShiftPos_C {n : ℕ} (j : Fin n) (c : ℝ) : coordShiftPos j (C c) = C c := by
  simp [coordShiftPos_def]

@[simp]
theorem coordShiftNeg_C {n : ℕ} (j : Fin n) (c : ℝ) : coordShiftNeg j (C c) = C c := by
  simp [coordShiftNeg_def]

@[simp]
theorem coordShiftExch_C {n : ℕ} (j k : Fin n) (c : ℝ) : coordShiftExch j k (C c) = C c := by
  simp [coordShiftExch_def]

@[simp]
theorem coordShiftPos_symm {n : ℕ} (j : Fin n) : (coordShiftPos j).symm = coordShiftNeg j := by
  simp [coordShiftPos_def, coordShiftNeg_def, Pi.single_neg]

@[simp]
theorem coordShiftNeg_symm {n : ℕ} (j : Fin n) : (coordShiftNeg j).symm = coordShiftPos j := by
  simp [coordShiftPos_def, coordShiftNeg_def, Pi.single_neg]

@[simp]
theorem coordShiftNeg_coordShiftPos {n : ℕ} (j : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    coordShiftNeg j (coordShiftPos j p) = p := by
  rw [← coordShiftPos_symm, AlgEquiv.symm_apply_apply]

@[simp]
theorem coordShiftPos_coordShiftNeg {n : ℕ} (j : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    coordShiftPos j (coordShiftNeg j p) = p := by
  rw [← coordShiftNeg_symm, AlgEquiv.symm_apply_apply]

@[simp]
theorem coordShiftExch_self {n : ℕ} (j : Fin n) : coordShiftExch j j = 1 := by
  simp [coordShiftExch_def]

@[simp]
theorem coordShiftExch_symm {n : ℕ} (j k : Fin n) :
    (coordShiftExch j k).symm = coordShiftExch k j := by simp [coordShiftExch_def]

/-- Pairwise exchange `coordShiftExch j k` factors as `coordShiftPos k ∘ coordShiftNeg j`. -/
theorem coordShiftExch_eq_comp {n : ℕ} (j k : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    coordShiftExch j k p = coordShiftPos k (coordShiftNeg j p) := by
  simp only [coordShiftExch_def, coordShiftPos_def, coordShiftNeg_def, taylorAlgEquiv_apply,
    taylor_taylor, Pi.single_neg, sub_eq_add_neg]

/-- Pairwise exchange `coordShiftExch j k` also factors as `coordShiftNeg j ∘ coordShiftPos k`. -/
theorem coordShiftExch_eq_comp' {n : ℕ} (j k : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    coordShiftExch j k p = coordShiftNeg j (coordShiftPos k p) := by
  simp only [coordShiftExch_def, coordShiftPos_def, coordShiftNeg_def, taylorAlgEquiv_apply,
    taylor_taylor, Pi.single_neg, sub_eq_add_neg, add_comm]

/-- The partial coordinate sum `x_S = ∑ k ∈ S, X k` over a coordinate subset `S`. -/
noncomputable def subsetCoordPoly {n : ℕ} (S : Finset (Fin n)) : MvPolynomial (Fin n) ℝ :=
  ∑ k ∈ S, X k

theorem subsetCoordPoly_def {n : ℕ} (S : Finset (Fin n)) :
    subsetCoordPoly S = ∑ k ∈ S, (X k : MvPolynomial (Fin n) ℝ) := rfl

@[simp, grind =]
theorem eval_subsetCoordPoly {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) :
    eval x (subsetCoordPoly S) = ∑ k ∈ S, x k := by simp [subsetCoordPoly_def]

@[simp]
theorem subsetCoordPoly_univ (n : ℕ) :
    subsetCoordPoly (Finset.univ : Finset (Fin n)) = totalCoordPoly n := rfl

@[simp]
theorem subsetCoordPoly_empty (n : ℕ) : subsetCoordPoly (∅ : Finset (Fin n)) = 0 := by
  simp [subsetCoordPoly_def]

theorem coordShiftPos_subsetCoordPoly_of_mem {n : ℕ} {S : Finset (Fin n)} {j : Fin n}
    (hj : j ∈ S) : coordShiftPos j (subsetCoordPoly S) = subsetCoordPoly S + 1 := by
  rw [subsetCoordPoly_def, map_sum]
  simp [Finset.sum_add_distrib, ← map_sum, Finset.sum_pi_single', hj, ← subsetCoordPoly_def]

theorem coordShiftPos_subsetCoordPoly_of_notMem {n : ℕ} {S : Finset (Fin n)} {j : Fin n}
    (hj : j ∉ S) : coordShiftPos j (subsetCoordPoly S) = subsetCoordPoly S := by
  rw [subsetCoordPoly_def, map_sum]
  simp [Finset.sum_add_distrib, ← map_sum, Finset.sum_pi_single', hj, ← subsetCoordPoly_def]

theorem coordShiftNeg_subsetCoordPoly_of_mem {n : ℕ} {S : Finset (Fin n)} {j : Fin n}
    (hj : j ∈ S) : coordShiftNeg j (subsetCoordPoly S) = subsetCoordPoly S - 1 := by
  rw [subsetCoordPoly_def, map_sum]
  simp [Finset.sum_add_distrib, ← map_sum, Finset.sum_pi_single', hj, ← subsetCoordPoly_def,
    sub_eq_add_neg]

theorem coordShiftNeg_subsetCoordPoly_of_notMem {n : ℕ} {S : Finset (Fin n)} {j : Fin n}
    (hj : j ∉ S) : coordShiftNeg j (subsetCoordPoly S) = subsetCoordPoly S := by
  rw [subsetCoordPoly_def, map_sum]
  simp [Finset.sum_add_distrib, ← map_sum, Finset.sum_pi_single', hj, ← subsetCoordPoly_def]

theorem coordShiftExch_subsetCoordPoly_of_mem {n : ℕ} {S : Finset (Fin n)} {j k : Fin n}
    (hj : j ∈ S) (hk : k ∈ S) : coordShiftExch j k (subsetCoordPoly S) = subsetCoordPoly S := by
  rw [coordShiftExch_eq_comp, coordShiftNeg_subsetCoordPoly_of_mem hj, map_sub,
    coordShiftPos_subsetCoordPoly_of_mem hk, map_one, add_sub_cancel_right]

theorem coordShiftExch_subsetCoordPoly_of_notMem {n : ℕ} {S : Finset (Fin n)} {j k : Fin n}
    (hj : j ∉ S) (hk : k ∉ S) : coordShiftExch j k (subsetCoordPoly S) = subsetCoordPoly S := by
  rw [coordShiftExch_eq_comp, coordShiftNeg_subsetCoordPoly_of_notMem hj,
    coordShiftPos_subsetCoordPoly_of_notMem hk]

@[simp]
theorem coordShiftPos_totalCoordPoly {n : ℕ} (j : Fin n) :
    coordShiftPos j (totalCoordPoly n) = totalCoordPoly n + 1 := by
  simpa using coordShiftPos_subsetCoordPoly_of_mem (Finset.mem_univ j)

@[simp]
theorem coordShiftNeg_totalCoordPoly {n : ℕ} (j : Fin n) :
    coordShiftNeg j (totalCoordPoly n) = totalCoordPoly n - 1 := by
  simpa using coordShiftNeg_subsetCoordPoly_of_mem (Finset.mem_univ j)

/-- Every pairwise exchange shift leaves the total coordinate sum `totalCoordPoly n` invariant. -/
@[simp]
theorem coordShiftExch_totalCoordPoly {n : ℕ} (j k : Fin n) :
    coordShiftExch j k (totalCoordPoly n) = totalCoordPoly n := by
  simpa using coordShiftExch_subsetCoordPoly_of_mem (Finset.mem_univ j) (Finset.mem_univ k)

/-- Shifting coordinate `j` forward fixes every polynomial independent of `X j`. -/
theorem coordShiftPos_of_notMem_vars {n : ℕ} {j : Fin n} {p : MvPolynomial (Fin n) ℝ}
    (hj : j ∉ p.vars) : coordShiftPos j p = p :=
  taylor_piSingle_of_notMem_vars 1 hj

/-- Shifting coordinate `j` backward fixes every polynomial independent of `X j`. -/
theorem coordShiftNeg_of_notMem_vars {n : ℕ} {j : Fin n} {p : MvPolynomial (Fin n) ℝ}
    (hj : j ∉ p.vars) : coordShiftNeg j p = p :=
  taylor_piSingle_of_notMem_vars (-1) hj

/-- Exchanging coordinates `j` and `k` fixes any polynomial independent of `X j` and `X k`. -/
theorem coordShiftExch_of_notMem_vars {n : ℕ} {j k : Fin n} {p : MvPolynomial (Fin n) ℝ}
    (hj : j ∉ p.vars) (hk : k ∉ p.vars) : coordShiftExch j k p = p := by
  rw [coordShiftExch_eq_comp, coordShiftNeg_of_notMem_vars hj, coordShiftPos_of_notMem_vars hk]

/-- The subset forward shift operator `F_S(p) = ∑ k ∈ S, (X_k + a_k) e^{∂_k} p`. -/
noncomputable def subsetForwardOp {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n)) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ where
  toFun p := ∑ k ∈ S, (X k + C (a k)) * coordShiftPos k p
  map_add' p q := by simp only [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' r p := by
    simp only [smul_eq_C_mul, RingHom.id_apply, map_mul, coordShiftPos_C, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

theorem subsetForwardOp_def {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n))
    (p : MvPolynomial (Fin n) ℝ) :
    subsetForwardOp a S p = ∑ k ∈ S, (X k + C (a k)) * coordShiftPos k p := rfl

@[simp, grind =]
theorem subsetForwardOp_apply {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n))
    (p : MvPolynomial (Fin n) ℝ) :
    subsetForwardOp a S p = ∑ k ∈ S, (X k + C (a k)) * coordShiftPos k p := rfl

/-- Pointwise evaluation of `subsetForwardOp a S p`. -/
@[grind =]
theorem eval_subsetForwardOp {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n))
    (x : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    eval x (subsetForwardOp a S p) = ∑ k ∈ S, (x k + a k) * eval (x + Pi.single k 1) p := by simp

/-- The subset backward shift operator `G_S(p) = ∑ j ∈ S, X_j e^{-∂_j} p`. -/
noncomputable def subsetBackwardOp {n : ℕ} (S : Finset (Fin n)) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ where
  toFun p := ∑ j ∈ S, X j * coordShiftNeg j p
  map_add' p q := by simp only [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' r p := by
    simp only [smul_eq_C_mul, RingHom.id_apply, map_mul, coordShiftNeg_C, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem subsetBackwardOp_def {n : ℕ} (S : Finset (Fin n)) (p : MvPolynomial (Fin n) ℝ) :
    subsetBackwardOp S p = ∑ j ∈ S, X j * coordShiftNeg j p := rfl

@[simp, grind =]
theorem subsetBackwardOp_apply {n : ℕ} (S : Finset (Fin n)) (p : MvPolynomial (Fin n) ℝ) :
    subsetBackwardOp S p = ∑ j ∈ S, X j * coordShiftNeg j p := rfl

/-- Pointwise evaluation of `subsetBackwardOp S p`. -/
@[grind =]
theorem eval_subsetBackwardOp {n : ℕ} (S : Finset (Fin n))
    (x : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    eval x (subsetBackwardOp S p) = ∑ j ∈ S, x j * eval (x - Pi.single j 1) p := by simp

/-- The subset exchange difference operator
`H_S(p) = ∑ j ∈ S, ∑ k ∈ S.erase j, X_j (X_k + a_k) (1 - e^{-∂_j + ∂_k}) p`. -/
noncomputable def subsetExchangeOp {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n)) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ where
  toFun p := ∑ j ∈ S, ∑ k ∈ S.erase j, X j * (X k + C (a k)) * (p - coordShiftExch j k p)
  map_add' p q := by
    simp only [map_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  map_smul' r p := by
    simp only [smul_eq_C_mul, RingHom.id_apply, map_mul, coordShiftExch_C, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

theorem subsetExchangeOp_def {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n))
    (p : MvPolynomial (Fin n) ℝ) :
    subsetExchangeOp a S p =
      ∑ j ∈ S, ∑ k ∈ S.erase j, X j * (X k + C (a k)) * (p - coordShiftExch j k p) := rfl

@[simp, grind =]
theorem subsetExchangeOp_apply {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n))
    (p : MvPolynomial (Fin n) ℝ) :
    subsetExchangeOp a S p =
      ∑ j ∈ S, ∑ k ∈ S.erase j, X j * (X k + C (a k)) * (p - coordShiftExch j k p) := rfl

/-- Pointwise evaluation of `subsetExchangeOp a S p`. -/
@[grind =]
theorem eval_subsetExchangeOp {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n))
    (x : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    eval x (subsetExchangeOp a S p) =
      ∑ j ∈ S, ∑ k ∈ S.erase j,
        x j * (x k + a k) * (eval x p - eval (x - Pi.single j 1 + Pi.single k 1) p) := by simp

end ShiftsAndSubsets

/-! ### Section 3: Birth/Death Rates and Multivariate Hahn Difference Operators -/

section HahnOperators

/-- The `j`-th Hahn birth rate polynomial `B_j(x) = (N - |x|)(x_j + a_j)`. -/
noncomputable def hahnBirthPoly {n : ℕ} (a : Fin n → ℝ) (N : ℝ) (j : Fin n) :
    MvPolynomial (Fin n) ℝ := (C N - totalCoordPoly n) * (X j + C (a j))

theorem hahnBirthPoly_def {n : ℕ} (a : Fin n → ℝ) (N : ℝ) (j : Fin n) :
    hahnBirthPoly a N j = (C N - totalCoordPoly n) * (X j + C (a j)) := rfl

@[simp, grind =]
theorem eval_hahnBirthPoly {n : ℕ} (a : Fin n → ℝ) (N : ℝ) (j : Fin n) (x : Fin n → ℝ) :
    eval x (hahnBirthPoly a N j) = (N - ∑ r : Fin n, x r) * (x j + a j) := by
  simp [hahnBirthPoly_def]

/-- The `j`-th Hahn death rate polynomial `D_j(x) = x_j (N - |x| + b)`. -/
noncomputable def hahnDeathPoly {n : ℕ} (b N : ℝ) (j : Fin n) :
    MvPolynomial (Fin n) ℝ := X j * (C N - totalCoordPoly n + C b)

theorem hahnDeathPoly_def {n : ℕ} (b N : ℝ) (j : Fin n) :
    hahnDeathPoly b N j = X j * (C N - totalCoordPoly n + C b) := rfl

@[simp, grind =]
theorem eval_hahnDeathPoly {n : ℕ} (b N : ℝ) (j : Fin n) (x : Fin n → ℝ) :
    eval x (hahnDeathPoly b N j) = x j * (N - ∑ r : Fin n, x r + b) := by
  simp [hahnDeathPoly_def]

/-- The birth-death Hahn difference operator
`H̃_0(p) = ∑ j, (B_j(x)(1 - e^{∂_j})p + D_j(x)(1 - e^{-∂_j})p)`. -/
noncomputable def hahnBirthDeathDiffOp {n : ℕ} (a : Fin n → ℝ) (b N : ℝ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ where
  toFun p := ∑ j : Fin n,
    (hahnBirthPoly a N j * (p - coordShiftPos j p) + hahnDeathPoly b N j * (p - coordShiftNeg j p))
  map_add' p q := by
    simp only [map_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  map_smul' r p := by
    simp only [smul_eq_C_mul, RingHom.id_apply, map_mul, coordShiftPos_C, coordShiftNeg_C,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem hahnBirthDeathDiffOp_def {n : ℕ} (a : Fin n → ℝ) (b N : ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    hahnBirthDeathDiffOp a b N p =
      ∑ j : Fin n, (hahnBirthPoly a N j * (p - coordShiftPos j p) +
        hahnDeathPoly b N j * (p - coordShiftNeg j p)) := rfl

@[simp, grind =]
theorem hahnBirthDeathDiffOp_apply {n : ℕ} (a : Fin n → ℝ) (b N : ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    hahnBirthDeathDiffOp a b N p =
      ∑ j : Fin n, (hahnBirthPoly a N j * (p - coordShiftPos j p) +
        hahnDeathPoly b N j * (p - coordShiftNeg j p)) := rfl

/-- Pointwise evaluation of `hahnBirthDeathDiffOp a b N p`. -/
@[grind =]
theorem eval_hahnBirthDeathDiffOp {n : ℕ} (a : Fin n → ℝ) (b N : ℝ) (x : Fin n → ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    eval x (hahnBirthDeathDiffOp a b N p) =
      ∑ j : Fin n,
        ((N - ∑ r : Fin n, x r) * (x j + a j) * (eval x p - eval (x + Pi.single j 1) p) +
          x j * (N - ∑ r : Fin n, x r + b) * (eval x p - eval (x - Pi.single j 1) p)) := by simp

/-- Factored representation of the birth-death difference operator:
`H̃_0(p) = ∑ j, (B_j(x) - D_j(x) e^{-∂_j})(1 - e^{∂_j})p`. -/
theorem hahnBirthDeathDiffOp_apply_factored {n : ℕ} (a : Fin n → ℝ) (b N : ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    hahnBirthDeathDiffOp a b N p =
      ∑ j : Fin n, (hahnBirthPoly a N j * (p - coordShiftPos j p) -
        hahnDeathPoly b N j * coordShiftNeg j (p - coordShiftPos j p)) := by
  rw [hahnBirthDeathDiffOp_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sub, coordShiftNeg_coordShiftPos]
  ring

/-- The nested exchange difference operator acting on coordinates `{j : Fin n | r ≤ j.1}`.
With 0-based coordinates, `hahnMinorDiffOp a 0` is `H̃_1`, and `hahnMinorDiffOp a (i - 1)` is `H̃_i`
for `1 ≤ i < n`. -/
noncomputable def hahnMinorDiffOp {n : ℕ} (a : Fin n → ℝ) (r : ℕ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  subsetExchangeOp a (Finset.univ.filter fun j : Fin n ↦ r ≤ (j : ℕ))

theorem hahnMinorDiffOp_def {n : ℕ} (a : Fin n → ℝ) (r : ℕ) :
    hahnMinorDiffOp a r =
      subsetExchangeOp a (Finset.univ.filter fun j : Fin n ↦ r ≤ (j : ℕ)) := rfl

/-- Explicit double-sum formula for `hahnMinorDiffOp a r`. -/
theorem hahnMinorDiffOp_apply {n : ℕ} (a : Fin n → ℝ) (r : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    hahnMinorDiffOp a r p =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ)),
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ) ∧ k ≠ j),
          X j * (X k + C (a k)) * (p - coordShiftExch j k p) := by
  rw [hahnMinorDiffOp_def, subsetExchangeOp_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have herase : (Finset.univ.filter fun k : Fin n ↦ r ≤ (k : ℕ)).erase j =
      Finset.univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ) ∧ k ≠ j) := by ext k; simp [and_comm]
  rw [herase]

@[simp]
theorem hahnMinorDiffOp_zero {n : ℕ} (a : Fin n → ℝ) :
    hahnMinorDiffOp a 0 = subsetExchangeOp a Finset.univ := by simp [hahnMinorDiffOp_def]

/-- The commuting family of `n` multivariate Hahn difference operators indexed by `i : Fin n`:
index `0` gives `H̃_0`, and positive indices `i` give `hahnMinorDiffOp a (i - 1)`. -/
noncomputable def hahnDiffOpFamily {n : ℕ} (a : Fin n → ℝ) (b N : ℝ) (i : Fin n) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  if (i : ℕ) = 0 then hahnBirthDeathDiffOp a b N else hahnMinorDiffOp a ((i : ℕ) - 1)

theorem hahnDiffOpFamily_def {n : ℕ} (a : Fin n → ℝ) (b N : ℝ) (i : Fin n) :
    hahnDiffOpFamily a b N i =
      if (i : ℕ) = 0 then hahnBirthDeathDiffOp a b N else hahnMinorDiffOp a ((i : ℕ) - 1) := rfl

@[simp]
theorem hahnDiffOpFamily_zero {n : ℕ} [NeZero n] (a : Fin n → ℝ) (b N : ℝ) :
    hahnDiffOpFamily a b N (0 : Fin n) = hahnBirthDeathDiffOp a b N := by
  simp [hahnDiffOpFamily_def]

theorem hahnDiffOpFamily_of_ne_zero {n : ℕ} (a : Fin n → ℝ) (b N : ℝ) {i : Fin n}
    (hi : (i : ℕ) ≠ 0) : hahnDiffOpFamily a b N i = hahnMinorDiffOp a ((i : ℕ) - 1) := by
  simp [hahnDiffOpFamily_def, hi]

@[simp]
theorem hahnDiffOpFamily_succ {n : ℕ} (a : Fin (n + 1) → ℝ) (b N : ℝ) (i : Fin n) :
    hahnDiffOpFamily a b N i.succ = hahnMinorDiffOp a i := by simp [hahnDiffOpFamily_def]

/-- The total multivariate Hahn difference operator `H̃_T = H̃_0 + H̃_1`. -/
noncomputable def hahnTotalDiffOp {n : ℕ} (a : Fin n → ℝ) (b N : ℝ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  hahnBirthDeathDiffOp a b N + hahnMinorDiffOp a 0

theorem hahnTotalDiffOp_def {n : ℕ} (a : Fin n → ℝ) (b N : ℝ) :
    hahnTotalDiffOp a b N = hahnBirthDeathDiffOp a b N + hahnMinorDiffOp a 0 := rfl

@[simp, grind =]
theorem hahnTotalDiffOp_apply {n : ℕ} (a : Fin n → ℝ) (b N : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    hahnTotalDiffOp a b N p = hahnBirthDeathDiffOp a b N p + hahnMinorDiffOp a 0 p := rfl

/-- Expanded three-sum formula for the total multivariate Hahn difference operator `H̃_T`. -/
theorem hahnTotalDiffOp_apply_expanded {n : ℕ} (a : Fin n → ℝ) (b N : ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    hahnTotalDiffOp a b N p =
      ∑ j : Fin n, (C N - totalCoordPoly n) * (X j + C (a j)) * (p - coordShiftPos j p) +
        ∑ j : Fin n, X j * (C N - totalCoordPoly n + C b) * (p - coordShiftNeg j p) +
        ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j,
          X j * (X k + C (a k)) * (p - coordShiftExch j k p) := by
  rw [hahnTotalDiffOp_apply, hahnBirthDeathDiffOp_apply, hahnMinorDiffOp_zero,
    subsetExchangeOp_apply, Finset.sum_add_distrib]
  rfl

/-- Pointwise evaluation of `hahnTotalDiffOp a b N p`. -/
@[grind =]
theorem eval_hahnTotalDiffOp {n : ℕ} (a : Fin n → ℝ) (b N : ℝ) (x : Fin n → ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    eval x (hahnTotalDiffOp a b N p) =
      ∑ j : Fin n, (N - ∑ r : Fin n, x r) * (x j + a j) * (eval x p - eval (x + Pi.single j 1) p) +
        ∑ j : Fin n, x j * (N - ∑ r : Fin n, x r + b) * (eval x p - eval (x - Pi.single j 1) p) +
        ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j,
          x j * (x k + a k) * (eval x p - eval (x - Pi.single j 1 + Pi.single k 1) p) := by
  rw [hahnTotalDiffOp_apply_expanded]; simp

end HahnOperators

end Papers.arxiv_2305_09170
