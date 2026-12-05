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

public import Papers.arxiv_2305_09170.OperatorProperties

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Degree Invariance and Symmetric-Group Equivariance of Hahn Difference Operators

This module establishes bounded-degree preservation and symmetric-group equivariance for the
multivariate Hahn difference operators defined in `Papers.arxiv_2305_09170.Operators`, together
with concrete non-vacuity checks at `n = 3, N = 4`:

1. **Degree invariance**: preservation of `MvPolynomial.restrictTotalDegree (Fin n) ℝ M` under
   `subsetExchangeOp`, `hahnBirthDeathDiffOp`, `hahnMinorDiffOp`, `hahnTotalDiffOp`, and
   `hahnDiffOpFamily`, proved via directional first- and second-order forward differences.
2. **Symmetric-group equivariance**: equivariance of `hahnTotalDiffOp` under arbitrary coordinate
   permutations `Equiv.Perm (Fin n)` and its mirror-reflection specialization `Fin.revPerm`,
   accompanied by concrete non-vacuity checks at `n = 3, N = 4`.

## Main declarations

* Degree invariance: `Papers.arxiv_2305_09170.subsetExchangeOp_mem_restrictTotalDegree`,
  `Papers.arxiv_2305_09170.hahnBirthDeathDiffOp_mem_restrictTotalDegree`,
  `Papers.arxiv_2305_09170.hahnMinorDiffOp_mem_restrictTotalDegree`,
  `Papers.arxiv_2305_09170.hahnTotalDiffOp_mem_restrictTotalDegree`,
  `Papers.arxiv_2305_09170.hahnDiffOpFamily_mem_restrictTotalDegree`.
* Permutation equivariance & witnesses: `Papers.arxiv_2305_09170.hahnTotalDiffOp_rename_equiv`,
  `Papers.arxiv_2305_09170.hahnTotalDiffOp_rename_revPerm`,
  `Papers.arxiv_2305_09170.hahn_operators_witness_three_four`.

## Source correspondence

* Ryu Sasaki, "Multivariate Hahn polynomials and difference equations", arXiv:2305.09170v3:
  * `\label{Hthinv}`: `Papers.arxiv_2305_09170.hahnBirthDeathDiffOp_mem_restrictTotalDegree`,
    `Papers.arxiv_2305_09170.hahnMinorDiffOp_mem_restrictTotalDegree`,
    `Papers.arxiv_2305_09170.hahnTotalDiffOp_mem_restrictTotalDegree`,
    `Papers.arxiv_2305_09170.hahnDiffOpFamily_mem_restrictTotalDegree`
  * `\label{sec:comments}` (`\mathfrak{S}_n` symmetry & mirror reflection):
    `Papers.arxiv_2305_09170.hahnTotalDiffOp_rename_equiv`,
    `Papers.arxiv_2305_09170.hahnTotalDiffOp_rename_revPerm`.
-/

@[expose] public section

namespace Papers.arxiv_2305_09170

open MvPolynomial

/-! ### Section 6: Degree Invariance of `V_M(x)` -/

section DegreeInvariance

private lemma sum_erase_comm {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (S : Finset α) (g : α → α → β) :
    ∑ j ∈ S, ∑ k ∈ S.erase j, g j k = ∑ k ∈ S, ∑ j ∈ S.erase k, g j k := by
  have hL : ∑ j ∈ S, ∑ k ∈ S.erase j, g j k = ∑ j ∈ S, ∑ k ∈ S, if k ≠ j then g j k else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_filter, Finset.filter_ne']
  have hR : ∑ k ∈ S, ∑ j ∈ S.erase k, g j k = ∑ k ∈ S, ∑ j ∈ S, if j ≠ k then g j k else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_filter, Finset.filter_ne']
  rw [hL, hR, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    by_cases h : j = k <;> simp [h, Ne.symm]

private lemma totalDegree_totalCoordPoly_le (n : ℕ) :
    (totalCoordPoly n).totalDegree ≤ 1 := by
  rw [totalCoordPoly_def]
  exact totalDegree_finsetSum_le fun r _ ↦ by simp [totalDegree_X]

private lemma totalDegree_mul_sub_taylor_le {n M : ℕ} {q p : MvPolynomial (Fin n) ℝ}
    (hq : q.totalDegree ≤ 1) (hp : p.totalDegree ≤ M) (h : Fin n → ℝ) :
    (q * (p - taylor h p)).totalDegree ≤ M := by
  have hdiff : p - taylor h p = -fwdDiff h p := by rw [fwdDiff_apply, neg_sub]
  rw [hdiff]
  by_cases hp0 : p.totalDegree = 0
  · have hz : fwdDiff h p = 0 := by
      simpa using iterate_fwdDiff_eq_zero_of_totalDegree_lt h (k := 1) (p := p) (by omega)
    simp [hz]
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_neg]
    have hfd := totalDegree_fwdDiff_le h p
    omega

private lemma totalDegree_mul_symmDiff_le {n M : ℕ} {q p : MvPolynomial (Fin n) ℝ}
    (hq : q.totalDegree ≤ 2) (hp : p.totalDegree ≤ M) (h : Fin n → ℝ) :
    (q * ((p - taylor h p) + (p - taylor (-h) p))).totalDegree ≤ M := by
  have hsecond :
      (p - taylor h p) + (p - taylor (-h) p) = -taylor (-h) ((fwdDiff h)^[2] p) := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [Function.iterate_succ_apply, Function.iterate_one]
    simp only [fwdDiff_apply, map_add, map_sub, map_neg, eval_taylor]
    have hx1 : x + -h + h = x := by abel
    rw [hx1]; ring
  rw [hsecond]
  by_cases hp2 : p.totalDegree < 2
  · rw [iterate_fwdDiff_eq_zero_of_totalDegree_lt h hp2, map_zero, neg_zero, mul_zero,
      totalDegree_zero]
    exact Nat.zero_le M
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_neg]
    have htd := (totalDegree_taylor_le (-h) _).trans (totalDegree_iterate_fwdDiff_le h 2 p)
    omega

/-- Every subset exchange operator `subsetExchangeOp a S` preserves the bounded-degree polynomial
space `restrictTotalDegree (Fin n) ℝ M`. -/
theorem subsetExchangeOp_mem_restrictTotalDegree {n M : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n))
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ restrictTotalDegree (Fin n) ℝ M) :
    subsetExchangeOp a S p ∈ restrictTotalDegree (Fin n) ℝ M := by
  rw [mem_restrictTotalDegree] at hp ⊢
  let L : MvPolynomial (Fin n) ℝ :=
    ∑ j ∈ S, ∑ k ∈ S.erase j, (C (a k) * X j) * (p - coordShiftExch j k p)
  let Q : MvPolynomial (Fin n) ℝ :=
    ∑ j ∈ S, ∑ k ∈ S.erase j, (X j * X k) * (p - coordShiftExch j k p)
  have hdecomp : subsetExchangeOp a S p = L + Q := by
    rw [subsetExchangeOp_apply]
    simp only [L, Q, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hL : L.totalDegree ≤ M := by
    refine totalDegree_finsetSum_le fun j _ ↦ totalDegree_finsetSum_le fun k _ ↦ ?_
    refine totalDegree_mul_sub_taylor_le ?_ hp _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  have h2Q : (Q + Q).totalDegree ≤ M := by
    have hswap : Q = ∑ j ∈ S, ∑ k ∈ S.erase j, (X j * X k) * (p - coordShiftExch k j p) := by
      have hc := sum_erase_comm S (fun j k ↦ (X j * X k) * (p - coordShiftExch j k p))
      exact hc.trans (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_comm (X k) (X j)])
    have hpair : Q + Q = ∑ j ∈ S, ∑ k ∈ S.erase j,
        (X j * X k) * ((p - coordShiftExch j k p) + (p - coordShiftExch k j p)) := by
      conv_lhs => rhs; rw [hswap]
      simp only [Q, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hpair]
    refine totalDegree_finsetSum_le fun j _ ↦ totalDegree_finsetSum_le fun k _ ↦ ?_
    have hneg :
        Pi.single (M := fun _ ↦ ℝ) j 1 - Pi.single k 1 =
          -(Pi.single (M := fun _ ↦ ℝ) k 1 - Pi.single j 1) := by abel
    have hq2 : (X j * X k : MvPolynomial (Fin n) ℝ).totalDegree ≤ 2 := by
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X]
    rw [coordShiftExch_def, coordShiftExch_def, taylorAlgEquiv_apply, taylorAlgEquiv_apply, hneg]
    exact totalDegree_mul_symmDiff_le hq2 hp (Pi.single (M := fun _ ↦ ℝ) k 1 - Pi.single j 1)
  have hQ : Q.totalDegree ≤ M := by
    have hhalf : Q = C (1 / 2 : ℝ) * (Q + Q) := by
      have h2 : (C (1 / 2 : ℝ) : MvPolynomial (Fin n) ℝ) * 2 = 1 := by
        rw [← map_ofNat C 2, ← map_mul]; norm_num
      calc
        Q = 1 * Q := (one_mul Q).symm
        _ = (C (1 / 2 : ℝ) * 2) * Q := by rw [h2]
        _ = C (1 / 2 : ℝ) * (Q + Q) := by ring
    rw [hhalf]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact h2Q)
  rw [hdecomp]
  exact (totalDegree_add L Q).trans (max_le hL hQ)

/-- The birth-death difference operator `H̃_0` preserves `restrictTotalDegree (Fin n) ℝ M`. -/
theorem hahnBirthDeathDiffOp_mem_restrictTotalDegree {n M : ℕ} (a : Fin n → ℝ) (b N : ℝ)
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ restrictTotalDegree (Fin n) ℝ M) :
    hahnBirthDeathDiffOp a b N p ∈ restrictTotalDegree (Fin n) ℝ M := by
  rw [mem_restrictTotalDegree] at hp ⊢
  rw [hahnBirthDeathDiffOp_apply]
  refine totalDegree_finsetSum_le fun j _ ↦ ?_
  have hsplit :
      hahnBirthPoly a N j * (p - coordShiftPos j p) +
          hahnDeathPoly b N j * (p - coordShiftNeg j p) =
        -(totalCoordPoly n * X j) * ((p - coordShiftPos j p) + (p - coordShiftNeg j p)) +
          (C N * X j - C (a j) * totalCoordPoly n + C (N * a j)) * (p - coordShiftPos j p) +
          (C (N + b) * X j) * (p - coordShiftNeg j p) := by
    rw [hahnBirthPoly_def, hahnDeathPoly_def, C_mul, C_add]; ring
  rw [hsplit]
  have h1 :
      (-(totalCoordPoly n * X j) *
          ((p - coordShiftPos j p) + (p - coordShiftNeg j p))).totalDegree ≤ M := by
    have hq2 : (-(totalCoordPoly n * X j)).totalDegree ≤ 2 := by
      rw [totalDegree_neg]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X]
      have htot := totalDegree_totalCoordPoly_le n
      omega
    have hneg : Pi.single (M := fun _ ↦ ℝ) j (-1) = -Pi.single (M := fun _ ↦ ℝ) j 1 :=
      Pi.single_neg j 1
    rw [coordShiftPos_def, coordShiftNeg_def, taylorAlgEquiv_apply, taylorAlgEquiv_apply, hneg]
    exact totalDegree_mul_symmDiff_le hq2 hp (Pi.single (M := fun _ ↦ ℝ) j 1)
  have h2 :
      ((C N * X j - C (a j) * totalCoordPoly n + C (N * a j)) *
          (p - coordShiftPos j p)).totalDegree ≤ M := by
    refine totalDegree_mul_sub_taylor_le ?_ hp (Pi.single (M := fun _ ↦ ℝ) j 1)
    refine (totalDegree_add _ _).trans (max_le ?_ (by rw [totalDegree_C]; exact Nat.zero_le 1))
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
    · exact (totalDegree_mul _ _).trans
        (by rw [totalDegree_C, zero_add]; exact totalDegree_totalCoordPoly_le n)
  have h3 : ((C (N + b) * X j) * (p - coordShiftNeg j p)).totalDegree ≤ M := by
    refine totalDegree_mul_sub_taylor_le ?_ hp (Pi.single (M := fun _ ↦ ℝ) j (-1))
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  exact (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le h1 h2)) h3)

/-- Every nested exchange operator `hahnMinorDiffOp a r` preserves
`restrictTotalDegree (Fin n) ℝ M`. -/
theorem hahnMinorDiffOp_mem_restrictTotalDegree {n M : ℕ} (a : Fin n → ℝ) (r : ℕ)
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ restrictTotalDegree (Fin n) ℝ M) :
    hahnMinorDiffOp a r p ∈ restrictTotalDegree (Fin n) ℝ M := by
  rw [hahnMinorDiffOp_def]
  exact subsetExchangeOp_mem_restrictTotalDegree a _ hp

/-- The total Hahn difference operator `H̃_T` preserves `restrictTotalDegree (Fin n) ℝ M`. -/
theorem hahnTotalDiffOp_mem_restrictTotalDegree {n M : ℕ} (a : Fin n → ℝ) (b N : ℝ)
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ restrictTotalDegree (Fin n) ℝ M) :
    hahnTotalDiffOp a b N p ∈ restrictTotalDegree (Fin n) ℝ M := by
  rw [hahnTotalDiffOp_apply]
  exact Submodule.add_mem _ (hahnBirthDeathDiffOp_mem_restrictTotalDegree a b N hp)
    (hahnMinorDiffOp_mem_restrictTotalDegree a 0 hp)

/-- Every operator in `hahnDiffOpFamily` preserves `restrictTotalDegree (Fin n) ℝ M`. -/
theorem hahnDiffOpFamily_mem_restrictTotalDegree {n M : ℕ} (a : Fin n → ℝ) (b N : ℝ) (i : Fin n)
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ restrictTotalDegree (Fin n) ℝ M) :
    hahnDiffOpFamily a b N i p ∈ restrictTotalDegree (Fin n) ℝ M := by
  rw [hahnDiffOpFamily_def]
  split_ifs
  · exact hahnBirthDeathDiffOp_mem_restrictTotalDegree a b N hp
  · exact hahnMinorDiffOp_mem_restrictTotalDegree a _ hp

end DegreeInvariance

/-! ### Section 7: Symmetric-Group Equivariance and Non-Vacuity Witnesses -/

section SymmetryAndWitnesses

private lemma rename_totalCoordPoly {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    rename σ (totalCoordPoly n) = totalCoordPoly n := by
  rw [totalCoordPoly_def, map_sum]
  simp only [rename_X]
  exact Equiv.sum_comp σ (fun r : Fin n ↦ (X r : MvPolynomial (Fin n) ℝ))

private lemma piSingle_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) (c : ℝ) :
    Pi.single (M := fun _ ↦ ℝ) (σ j) c ∘ σ = Pi.single (M := fun _ ↦ ℝ) j c := by
  funext r
  simp only [Function.comp_apply]
  by_cases h : r = j
  · subst h; simp
  · simp [h, show σ r ≠ σ j from fun heq ↦ h (σ.injective heq)]

private lemma coordShiftPos_rename_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n)
    (p : MvPolynomial (Fin n) ℝ) :
    coordShiftPos (σ j) (rename σ p) = rename σ (coordShiftPos j p) := by
  simp only [coordShiftPos_def, taylorAlgEquiv_apply, taylor_rename, piSingle_comp_perm]

private lemma coordShiftNeg_rename_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n)
    (p : MvPolynomial (Fin n) ℝ) :
    coordShiftNeg (σ j) (rename σ p) = rename σ (coordShiftNeg j p) := by
  simp only [coordShiftNeg_def, taylorAlgEquiv_apply, taylor_rename, piSingle_comp_perm]

private lemma coordShiftExch_rename_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (j k : Fin n)
    (p : MvPolynomial (Fin n) ℝ) :
    coordShiftExch (σ j) (σ k) (rename σ p) = rename σ (coordShiftExch j k p) := by
  rw [coordShiftExch_eq_comp, coordShiftExch_eq_comp, coordShiftNeg_rename_perm,
    coordShiftPos_rename_perm]

/-- `S_n`-equivariance of the total multivariate Hahn difference operator `H̃_T`: simultaneously
permuting the variables `x ↦ σ x` and parameters `a ↦ a ∘ σ⁻¹` intertwines `hahnTotalDiffOp`. -/
theorem hahnTotalDiffOp_rename_equiv {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n → ℝ)
    (b N : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    hahnTotalDiffOp (a ∘ σ.symm) b N (rename σ p) = rename σ (hahnTotalDiffOp a b N p) := by
  rw [hahnTotalDiffOp_apply_expanded, hahnTotalDiffOp_apply_expanded, map_add, map_add, map_sum,
    map_sum, map_sum]
  congr 1
  · congr 1
    · rw [← Equiv.sum_comp σ]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp [rename_totalCoordPoly, coordShiftPos_rename_perm]
    · rw [← Equiv.sum_comp σ]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp [rename_totalCoordPoly, coordShiftNeg_rename_perm]
  · rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum]; symm
    refine Finset.sum_equiv σ (fun k ↦ by simp [σ.injective.eq_iff]) fun k _ ↦ ?_
    simp [coordShiftExch_rename_perm]

/-- Mirror-reflection equivariance of `hahnTotalDiffOp` under reversing coordinates and parameters
via `Fin.revPerm`. -/
theorem hahnTotalDiffOp_rename_revPerm {n : ℕ} (a : Fin n → ℝ) (b N : ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    hahnTotalDiffOp (a ∘ Fin.rev) b N (rename Fin.revPerm p) =
      rename Fin.revPerm (hahnTotalDiffOp a b N p) := by
  have h := hahnTotalDiffOp_rename_equiv (Fin.revPerm (n := n)) a b N p
  have hfun : ((Fin.revPerm (n := n)).symm : Fin n → Fin n) = Fin.rev := rfl
  rwa [hfun] at h

/-- Concrete intended-domain non-vacuity witness at `n = 3, N = 4` verifying lattice cardinality
`35`, polynomial-space dimension `35`, nontrivial action of `hahnTotalDiffOp`, zero-mode
annihilation by `hahnMinorDiffOp`, operator commutativity, degree invariance, and mirror-reflection
equivariance. -/
theorem hahn_operators_witness_three_four :
    (simplexLattice 3 4).card = 35 ∧
      Module.finrank ℝ (restrictTotalDegree (Fin 3) ℝ 4) = 35 ∧
      eval ![1, 1, 0] (hahnTotalDiffOp ![1, 2, 3] 5 4 (X 0)) = 7 ∧
      hahnMinorDiffOp ![1, 2, 3] 1 (X 0) = 0 ∧
      hahnTotalDiffOp ![1, 2, 3] 5 4 (hahnMinorDiffOp ![1, 2, 3] 1 (X 1)) =
        hahnMinorDiffOp ![1, 2, 3] 1 (hahnTotalDiffOp ![1, 2, 3] 5 4 (X 1)) ∧
      hahnTotalDiffOp ![1, 2, 3] 5 4 (X 0) ∈ restrictTotalDegree (Fin 3) ℝ 4 ∧
      hahnTotalDiffOp (![1, 2, 3] ∘ Fin.rev) 5 4 (rename Fin.revPerm (X 0)) =
        rename Fin.revPerm (hahnTotalDiffOp ![1, 2, 3] 5 4 (X 0)) := by
  have hcard : (simplexLattice 3 4).card = 35 := by rw [card_simplexLattice]; decide
  have hdim : Module.finrank ℝ (restrictTotalDegree (Fin 3) ℝ 4) = 35 := by
    rw [finrank_restrictTotalDegree_eq_card_simplexLattice, card_simplexLattice_type]; decide
  have heval : eval ![1, 1, 0] (hahnTotalDiffOp ![1, 2, 3] 5 4 (X 0)) = 7 := by
    rw [eval_hahnTotalDiffOp]
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), sub_add_cancel, sub_self, mul_zero,
      sub_zero, Fin.sum_univ_three, eval_X, Pi.add_apply, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Pi.single_apply]
    norm_num
  have hzero : hahnMinorDiffOp ![1, 2, 3] 1 (X 0) = 0 := by
    refine hahnMinorDiffOp_eq_zero_of_vars_lt _ fun v hv ↦ ?_
    simp only [vars_X, Finset.mem_singleton] at hv; subst hv; simp
  have hcomm :
      hahnTotalDiffOp ![1, 2, 3] 5 4 (hahnMinorDiffOp ![1, 2, 3] 1 (X 1)) =
        hahnMinorDiffOp ![1, 2, 3] 1 (hahnTotalDiffOp ![1, 2, 3] 5 4 (X 1)) := by
    have hc := commute_hahnTotalDiffOp_hahnDiffOpFamily ![1, 2, 3] 5 4 (2 : Fin 3)
    have h2 : hahnDiffOpFamily ![1, 2, 3] 5 4 (2 : Fin 3) = hahnMinorDiffOp ![1, 2, 3] 1 := by
      simp [hahnDiffOpFamily_def]
    rw [h2] at hc; exact LinearMap.congr_fun hc.eq (X 1)
  have hmem : hahnTotalDiffOp ![1, 2, 3] 5 4 (X 0) ∈ restrictTotalDegree (Fin 3) ℝ 4 := by
    refine hahnTotalDiffOp_mem_restrictTotalDegree _ _ _ ?_
    rw [mem_restrictTotalDegree, totalDegree_X]; omega
  exact ⟨hcard, hdim, heval, hzero, hcomm, hmem, hahnTotalDiffOp_rename_revPerm ![1, 2, 3] 5 4 _⟩

end SymmetryAndWitnesses

end Papers.arxiv_2305_09170
