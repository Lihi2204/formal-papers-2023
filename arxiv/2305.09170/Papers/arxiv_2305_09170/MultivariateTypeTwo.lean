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
public import Papers.arxiv_2305_09170.BivariateTypeTwo

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Multivariate Type-Two Hahn Eigenpolynomials and Eigenvalue Theorem

This module formalizes Sections 3.3, 3.4, and Appendix B of Ryu Sasaki, "Multivariate Hahn
polynomials and difference equations" (`arXiv:2305.09170v3`):

1. **Tail coordinates and parameters**: `tailCoordPoly i = ∑_{j > i} X j` and
   `tailParamSum a i = ∑_{j > i} a j`.
2. **Bivariate embedding & multivariate type-two polynomials**:
   `embedBivPoly i` substituting `(X₀, X₁) ↦ (X i, tailCoordPoly i)` and
   `typeTwoHahnPoly a i m`.
3. **Degree-one type-two eigenpolynomials**:
   `typeTwoDegOnePoly a i = hahnMinorDiffOp a i (X i) = a_{>i} X_i - a_i X_{>i}`, relation
   `-typeTwoHahnPoly a i 1`, and its eigenrelations.
4. **Reduced operator & Appendix B**:
   reduction of `hahnMinorDiffOp a i` to `hahnReducedBivDiffOp`, annihilation for `r > i`,
   telescoping decompositions of `hahnMinorDiffOp a r - hahnMinorDiffOp a i` (`r ≤ i`) and
   `hahnBirthDeathDiffOp a b N`, and the full Eigenvalue Theorem for `typeTwoHahnPoly a i m`.

## Main declarations

* `Papers.arxiv_2305_09170.tailCoordPoly`, `Papers.arxiv_2305_09170.eval_tailCoordPoly`,
  `Papers.arxiv_2305_09170.tailParamSum`.
* `Papers.arxiv_2305_09170.embedBivPoly`, `Papers.arxiv_2305_09170.eval_embedBivPoly`,
  `Papers.arxiv_2305_09170.totalDegree_embedBivPoly_le`,
  `Papers.arxiv_2305_09170.vars_embedBivPoly_subset`,
  `Papers.arxiv_2305_09170.typeTwoHahnPoly`, `Papers.arxiv_2305_09170.eval_typeTwoHahnPoly`,
  `Papers.arxiv_2305_09170.typeTwoHahnPoly_zero`, `Papers.arxiv_2305_09170.typeTwoHahnPoly_one`,
  `Papers.arxiv_2305_09170.totalDegree_typeTwoHahnPoly_le`.
* `Papers.arxiv_2305_09170.typeTwoDegOnePoly`, `Papers.arxiv_2305_09170.typeTwoDegOnePoly_eq`,
  `Papers.arxiv_2305_09170.typeTwoDegOnePoly_eq_neg_typeTwoHahnPoly_one`,
  `Papers.arxiv_2305_09170.hahnMinorDiffOp_typeTwoDegOnePoly_self`,
  `Papers.arxiv_2305_09170.hahnTotalDiffOp_typeTwoDegOnePoly`,
  `Papers.arxiv_2305_09170.hahnMinorDiffOp_typeTwoDegOnePoly_of_gt`.
* `Papers.arxiv_2305_09170.hahnMinorDiffOp_embedBivPoly_self`,
  `Papers.arxiv_2305_09170.hahnMinorDiffOp_embedBivPoly_of_gt`,
  `Papers.arxiv_2305_09170.hahnMinorDiffOp_sub_self_embedBivPoly`,
  `Papers.arxiv_2305_09170.hahnBirthDeathDiffOp_embedBivPoly`.
* `Papers.arxiv_2305_09170.hahnMinorDiffOp_typeTwoHahnPoly_self`,
  `Papers.arxiv_2305_09170.hahnMinorDiffOp_typeTwoHahnPoly_of_gt`,
  `Papers.arxiv_2305_09170.hahnMinorDiffOp_typeTwoHahnPoly_of_le`,
  `Papers.arxiv_2305_09170.hahnBirthDeathDiffOp_typeTwoHahnPoly`,
  `Papers.arxiv_2305_09170.hahnTotalDiffOp_typeTwoHahnPoly`.
-/

@[expose] public section

namespace Papers.arxiv_2305_09170

open MvPolynomial Finset

/-! ### 1. Tail Coordinates and Parameters -/

section TailSums

/-- The upper-tail coordinate polynomial `x_{>i} = ∑_{j > i} X j`. -/
noncomputable def tailCoordPoly {n : ℕ} (i : Fin n) : MvPolynomial (Fin n) ℝ :=
  ∑ j ∈ univ.filter (fun j : Fin n ↦ i < j), X j

theorem tailCoordPoly_def {n : ℕ} (i : Fin n) :
    tailCoordPoly i = ∑ j ∈ univ.filter (fun j : Fin n ↦ i < j), (X j : MvPolynomial (Fin n) ℝ) :=
  rfl

@[simp, grind =]
theorem eval_tailCoordPoly {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    eval x (tailCoordPoly i) = ∑ j ∈ univ.filter (fun j : Fin n ↦ i < j), x j := by
  simp [tailCoordPoly_def]

/-- The upper-tail parameter sum `a_{>i} = ∑_{j > i} a j`. -/
def tailParamSum {n : ℕ} (a : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ univ.filter (fun j : Fin n ↦ i < j), a j

theorem tailParamSum_def {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    tailParamSum a i = ∑ j ∈ univ.filter (fun j : Fin n ↦ i < j), a j := rfl

private lemma tailCoordPoly_eq_subsetCoordPoly {n : ℕ} (i : Fin n) :
    tailCoordPoly i = subsetCoordPoly (univ.filter fun j : Fin n ↦ i < j) := rfl

end TailSums

/-! ### 2. Bivariate-to-Multivariate Embedding and Type-Two Hahn Polynomials -/

section EmbedAndTypeTwo

/-- The `ℝ`-algebra homomorphism embedding `MvPolynomial (Fin 2) ℝ` into `MvPolynomial (Fin n) ℝ`
via `X 0 ↦ X i` and `X 1 ↦ tailCoordPoly i`. -/
noncomputable def embedBivPoly {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval ![X i, tailCoordPoly i] p

theorem embedBivPoly_def {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin 2) ℝ) :
    embedBivPoly i p = MvPolynomial.aeval ![X i, tailCoordPoly i] p := rfl

@[simp] theorem embedBivPoly_X_zero {n : ℕ} (i : Fin n) :
    embedBivPoly i (X 0) = (X i : MvPolynomial (Fin n) ℝ) := by simp [embedBivPoly_def]

@[simp] theorem embedBivPoly_X_one {n : ℕ} (i : Fin n) :
    embedBivPoly i (X 1) = tailCoordPoly i := by simp [embedBivPoly_def]

@[simp] theorem embedBivPoly_one {n : ℕ} (i : Fin n) :
    embedBivPoly i 1 = 1 := map_one (MvPolynomial.aeval ![X i, tailCoordPoly i])

@[simp] theorem embedBivPoly_C {n : ℕ} (i : Fin n) (c : ℝ) :
    embedBivPoly i (C c) = C c := by simp [embedBivPoly_def]

@[simp] theorem embedBivPoly_add {n : ℕ} (i : Fin n) (p q : MvPolynomial (Fin 2) ℝ) :
    embedBivPoly i (p + q) = embedBivPoly i p + embedBivPoly i q :=
  map_add (MvPolynomial.aeval ![X i, tailCoordPoly i]) p q

@[simp] theorem embedBivPoly_sub {n : ℕ} (i : Fin n) (p q : MvPolynomial (Fin 2) ℝ) :
    embedBivPoly i (p - q) = embedBivPoly i p - embedBivPoly i q :=
  map_sub (MvPolynomial.aeval ![X i, tailCoordPoly i]) p q

@[simp] theorem embedBivPoly_neg {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin 2) ℝ) :
    embedBivPoly i (-p) = -embedBivPoly i p :=
  map_neg (MvPolynomial.aeval ![X i, tailCoordPoly i]) p

@[simp] theorem embedBivPoly_mul {n : ℕ} (i : Fin n) (p q : MvPolynomial (Fin 2) ℝ) :
    embedBivPoly i (p * q) = embedBivPoly i p * embedBivPoly i q :=
  map_mul (MvPolynomial.aeval ![X i, tailCoordPoly i]) p q

@[simp] theorem embedBivPoly_smul {n : ℕ} (i : Fin n) (c : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    embedBivPoly i (c • p) = c • embedBivPoly i p := by
  rw [embedBivPoly_def, smul_eq_C_mul, smul_eq_C_mul, map_mul, aeval_C, algebraMap_eq]; rfl

@[simp, grind =]
theorem eval_embedBivPoly {n : ℕ} (i : Fin n) (x : Fin n → ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    eval x (embedBivPoly i p) = eval ![x i, eval x (tailCoordPoly i)] p := by
  have hcomp :
      (MvPolynomial.aeval x).comp (MvPolynomial.aeval ![X i, tailCoordPoly i]) =
        MvPolynomial.aeval ![x i, eval x (tailCoordPoly i)] := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_; fin_cases k <;> simp
  exact DFunLike.congr_fun hcomp p

/-- Embedding a bivariate polynomial via `embedBivPoly i` does not increase total degree. -/
theorem totalDegree_embedBivPoly_le {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin 2) ℝ) :
    (embedBivPoly i p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, embedBivPoly_def, map_sum]
  refine totalDegree_finsetSum_le fun d hd ↦ ?_
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), map_mul,
    map_prod (MvPolynomial.aeval (R := ℝ) ![X i, tailCoordPoly i]), aeval_C, algebraMap_eq]
  set q : MvPolynomial (Fin n) ℝ :=
    ∏ k : Fin 2, aeval ![X i, tailCoordPoly i] ((X k : MvPolynomial (Fin 2) ℝ) ^ d k)
  have hC : (C (p.coeff d) * q).totalDegree ≤ q.totalDegree := by
    simpa [Algebra.smul_def] using totalDegree_smul_le (p.coeff d) q
  have hk_le : ∀ k : Fin 2,
      (aeval ![X i, tailCoordPoly i] (X k : MvPolynomial (Fin 2) ℝ)).totalDegree ≤ 1 := by
    intro k; fin_cases k
    · simp only [aeval_X]; exact (totalDegree_X (R := ℝ) i).le
    · simp only [aeval_X]; change (tailCoordPoly i).totalDegree ≤ 1; rw [tailCoordPoly_def]
      exact totalDegree_finsetSum_le fun j _ ↦ (totalDegree_X (R := ℝ) j).le
  have hprod : q.totalDegree ≤ d.sum fun _ e ↦ e := by
    refine (totalDegree_finsetProd univ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [map_pow]; exact (totalDegree_pow _ _).trans (by nlinarith [hk_le k])
  exact hC.trans (hprod.trans (le_totalDegree hd))

/-- Every variable appearing in `embedBivPoly i p` has index at least `i`. -/
theorem vars_embedBivPoly_subset {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin 2) ℝ) :
    (embedBivPoly i p).vars ⊆ univ.filter (fun j : Fin n ↦ i ≤ j) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [embedBivPoly_def, aeval_monomial, algebraMap_eq]
    refine (vars_mul _ _).trans (union_subset (by simp) ?_)
    refine (vars_prod _).trans (biUnion_subset.mpr fun k _ ↦ (vars_pow _ _).trans ?_)
    fin_cases k
    · simp
    · change (tailCoordPoly i).vars ⊆ univ.filter (fun j : Fin n ↦ i ≤ j)
      rw [tailCoordPoly_def]
      refine (vars_sum_subset _ _).trans (biUnion_subset.mpr fun j hj v hv ↦ ?_)
      rw [vars_X, mem_singleton] at hv; subst hv
      simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact le_of_lt hj
  | add p q hp hq =>
    rw [embedBivPoly_add]; exact (vars_add_subset _ _).trans (union_subset hp hq)

/-- The degree-`m` multivariate type-two Hahn eigenpolynomial
`\mathcal{P}_m^{(i)}(x_i, x_{>i}; a_i, a_{>i})` in `MvPolynomial (Fin n) ℝ`. -/
noncomputable def typeTwoHahnPoly {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (m : ℕ) :
    MvPolynomial (Fin n) ℝ :=
  embedBivPoly i (hahnTypeTwoBivPoly (a i) (tailParamSum a i) m)

theorem typeTwoHahnPoly_def {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (m : ℕ) :
    typeTwoHahnPoly a i m = embedBivPoly i (hahnTypeTwoBivPoly (a i) (tailParamSum a i) m) := rfl

@[simp, grind =]
theorem eval_typeTwoHahnPoly {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (m : ℕ) (x : Fin n → ℝ) :
    eval x (typeTwoHahnPoly a i m) =
      eval ![x i, ∑ j ∈ univ.filter (fun j : Fin n ↦ i < j), x j]
        (hahnTypeTwoBivPoly (a i) (tailParamSum a i) m) := by
  simp [typeTwoHahnPoly_def]

@[simp, grind =]
theorem typeTwoHahnPoly_zero {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    typeTwoHahnPoly a i 0 = 1 := by simp [typeTwoHahnPoly_def]

/-- Degree-one multivariate type-two Hahn polynomial:
`typeTwoHahnPoly a i 1 = C (a i) * tailCoordPoly i - C (tailParamSum a i) * X i`. -/
theorem typeTwoHahnPoly_one {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    typeTwoHahnPoly a i 1 = C (a i) * tailCoordPoly i - C (tailParamSum a i) * X i := by
  simp [typeTwoHahnPoly_def, hahnTypeTwoBivPoly_one]

/-- The total degree of `typeTwoHahnPoly a i m` is at most `m`. -/
theorem totalDegree_typeTwoHahnPoly_le {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (m : ℕ) :
    (typeTwoHahnPoly a i m).totalDegree ≤ m :=
  (totalDegree_embedBivPoly_le i _).trans (totalDegree_hahnTypeTwoBivPoly_le _ _ m)

end EmbedAndTypeTwo

/-! ### 3. Degree-One Type-Two Eigenpolynomials -/

section DegreeOne

/-- The degree-one type-two eigenpolynomial `t_i = \widetilde{\mathcal H}_i x_i`. -/
noncomputable def typeTwoDegOnePoly {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    MvPolynomial (Fin n) ℝ :=
  hahnMinorDiffOp a i (X i)

theorem typeTwoDegOnePoly_def {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    typeTwoDegOnePoly a i = hahnMinorDiffOp a i (X i) := rfl

/-- Explicit formula `t_i = a_{>i} x_i - a_i x_{>i}`. -/
theorem typeTwoDegOnePoly_eq {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    typeTwoDegOnePoly a i = C (tailParamSum a i) * X i - C (a i) * tailCoordPoly i := by
  rw [typeTwoDegOnePoly_def, hahnMinorDiffOp_apply]
  set S : Finset (Fin n) := univ.filter fun j : Fin n ↦ (i : ℕ) ≤ (j : ℕ)
  set T : Finset (Fin n) := univ.filter fun j : Fin n ↦ i < j
  have hiS : i ∈ S := by simp [S]
  have hSerase : S.erase i = T := by
    ext j; simp only [S, T, mem_erase, mem_filter, mem_univ, true_and, Fin.lt_def]; omega
  rw [← Finset.add_sum_erase S _ hiS, hSerase]
  have hfirst :
      ∑ k ∈ univ.filter (fun k : Fin n ↦ (i : ℕ) ≤ (k : ℕ) ∧ k ≠ i),
          X i * (X k + C (a k)) * (X i - coordShiftExch i k (X i)) =
        X i * (tailCoordPoly i + C (tailParamSum a i)) := by
    have hfilt : univ.filter (fun k : Fin n ↦ (i : ℕ) ≤ (k : ℕ) ∧ k ≠ i) = T := by
      ext k; simp only [T, mem_filter, mem_univ, true_and, Fin.lt_def]; omega
    rw [hfilt, tailCoordPoly_def, tailParamSum_def, map_sum, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [coordShiftExch_X, Pi.single_eq_of_ne (Ne.symm (ne_of_gt (mem_filter.mp hk).2))]
  have hsecond :
      ∑ j ∈ T, ∑ k ∈ univ.filter (fun k : Fin n ↦ (i : ℕ) ≤ (k : ℕ) ∧ k ≠ j),
          X j * (X k + C (a k)) * (X i - coordShiftExch j k (X i)) =
        -(tailCoordPoly i * (X i + C (a i))) := by
    rw [tailCoordPoly_def, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := ne_of_gt (mem_filter.mp hj).2
    have hi_mem : i ∈ univ.filter (fun k : Fin n ↦ (i : ℕ) ≤ (k : ℕ) ∧ k ≠ j) := by
      simp [Ne.symm hji]
    rw [← Finset.add_sum_erase _ _ hi_mem]
    have hzero :
        ∑ k ∈ (univ.filter (fun k : Fin n ↦ (i : ℕ) ≤ (k : ℕ) ∧ k ≠ j)).erase i,
            X j * (X k + C (a k)) * (X i - coordShiftExch j k (X i)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hki : k ≠ i := (mem_erase.mp hk).1
      simp [coordShiftExch_X, Pi.single_eq_of_ne (Ne.symm hji), Pi.single_eq_of_ne (Ne.symm hki)]
    rw [hzero, add_zero]
    simp [coordShiftExch_X, Pi.single_eq_of_ne (Ne.symm hji)]
  rw [hfirst, hsecond]; ring

/-- Relation `t_i = -\mathcal{P}_1^{(i)}` between degree-one type-two polynomials. -/
theorem typeTwoDegOnePoly_eq_neg_typeTwoHahnPoly_one {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    typeTwoDegOnePoly a i = -typeTwoHahnPoly a i 1 := by
  rw [typeTwoDegOnePoly_eq, typeTwoHahnPoly_one]; ring

end DegreeOne

/-! ### 4. Shift Intertwining and Reduced Operator Identities -/

section ReducedOperator

private lemma algHom_embedBivPoly_eq_bivShift {n : ℕ}
    (φ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ)
    (i : Fin n) (dx dy : ℝ)
    (h0 : φ (X i) = X i + C dx) (h1 : φ (tailCoordPoly i) = tailCoordPoly i + C dy)
    (p : MvPolynomial (Fin 2) ℝ) :
    φ (embedBivPoly i p) = embedBivPoly i (bivShift dx dy p) := by
  have hcomp :
      φ.comp (MvPolynomial.aeval ![X i, tailCoordPoly i]) =
        (MvPolynomial.aeval ![X i, tailCoordPoly i]).comp (bivShift dx dy).toAlgHom := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_; fin_cases k <;> simp [h0, h1]
  exact DFunLike.congr_fun hcomp p

private lemma notMem_vars_embedBivPoly_of_lt {n : ℕ} {i j : Fin n} (hji : j < i)
    (p : MvPolynomial (Fin 2) ℝ) : j ∉ (embedBivPoly i p).vars := fun hv ↦
  absurd (mem_filter.mp (vars_embedBivPoly_subset i p hv)).2 (not_le_of_gt hji)

private lemma coordShiftPos_embedBivPoly_self {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin 2) ℝ) :
    coordShiftPos i (embedBivPoly i p) = embedBivPoly i (bivShift 1 0 p) :=
  algHom_embedBivPoly_eq_bivShift (coordShiftPos i).toAlgHom i 1 0 (by simp)
    (by simp [tailCoordPoly_eq_subsetCoordPoly, coordShiftPos_subsetCoordPoly_of_notMem]) p

private lemma coordShiftPos_embedBivPoly_of_lt {n : ℕ} {i j : Fin n} (hij : i < j)
    (p : MvPolynomial (Fin 2) ℝ) :
    coordShiftPos j (embedBivPoly i p) = embedBivPoly i (bivShift 0 1 p) :=
  algHom_embedBivPoly_eq_bivShift (coordShiftPos j).toAlgHom i 0 1
    (by simp [Pi.single_eq_of_ne (ne_of_lt hij)])
    (by simpa [tailCoordPoly_eq_subsetCoordPoly] using
      coordShiftPos_subsetCoordPoly_of_mem (mem_filter.mpr ⟨mem_univ j, hij⟩)) p

private lemma coordShiftPos_embedBivPoly_of_gt {n : ℕ} {i j : Fin n} (hji : j < i)
    (p : MvPolynomial (Fin 2) ℝ) : coordShiftPos j (embedBivPoly i p) = embedBivPoly i p :=
  coordShiftPos_of_notMem_vars (notMem_vars_embedBivPoly_of_lt hji p)

private lemma coordShiftNeg_embedBivPoly_self {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin 2) ℝ) :
    coordShiftNeg i (embedBivPoly i p) = embedBivPoly i (bivShift (-1) 0 p) :=
  algHom_embedBivPoly_eq_bivShift (coordShiftNeg i).toAlgHom i (-1) 0 (by simp)
    (by simp [tailCoordPoly_eq_subsetCoordPoly, coordShiftNeg_subsetCoordPoly_of_notMem]) p

private lemma coordShiftNeg_embedBivPoly_of_lt {n : ℕ} {i j : Fin n} (hij : i < j)
    (p : MvPolynomial (Fin 2) ℝ) :
    coordShiftNeg j (embedBivPoly i p) = embedBivPoly i (bivShift 0 (-1) p) :=
  algHom_embedBivPoly_eq_bivShift (coordShiftNeg j).toAlgHom i 0 (-1)
    (by simp [Pi.single_eq_of_ne (ne_of_lt hij)])
    (by simpa [tailCoordPoly_eq_subsetCoordPoly, sub_eq_add_neg] using
      coordShiftNeg_subsetCoordPoly_of_mem (mem_filter.mpr ⟨mem_univ j, hij⟩)) p

private lemma coordShiftNeg_embedBivPoly_of_gt {n : ℕ} {i j : Fin n} (hji : j < i)
    (p : MvPolynomial (Fin 2) ℝ) : coordShiftNeg j (embedBivPoly i p) = embedBivPoly i p :=
  coordShiftNeg_of_notMem_vars (notMem_vars_embedBivPoly_of_lt hji p)

private lemma coordShiftExch_embedBivPoly_self_lt {n : ℕ} {i k : Fin n} (hik : i < k)
    (p : MvPolynomial (Fin 2) ℝ) :
    coordShiftExch i k (embedBivPoly i p) = embedBivPoly i (bivShift (-1) 1 p) := by
  rw [coordShiftExch_eq_comp, coordShiftNeg_embedBivPoly_self,
    coordShiftPos_embedBivPoly_of_lt hik, bivShift_comp_apply]; norm_num

private lemma coordShiftExch_embedBivPoly_lt_self {n : ℕ} {i j : Fin n} (hij : i < j)
    (p : MvPolynomial (Fin 2) ℝ) :
    coordShiftExch j i (embedBivPoly i p) = embedBivPoly i (bivShift 1 (-1) p) := by
  rw [coordShiftExch_eq_comp, coordShiftNeg_embedBivPoly_of_lt hij,
    coordShiftPos_embedBivPoly_self, bivShift_comp_apply]; norm_num

private lemma coordShiftExch_embedBivPoly_of_lt_lt {n : ℕ} {i j k : Fin n}
    (hij : i < j) (hik : i < k) (p : MvPolynomial (Fin 2) ℝ) :
    coordShiftExch j k (embedBivPoly i p) = embedBivPoly i p := by
  rw [coordShiftExch_eq_comp, coordShiftNeg_embedBivPoly_of_lt hij,
    coordShiftPos_embedBivPoly_of_lt hik, bivShift_comp_apply]; norm_num

/-- Restriction of `\widetilde{\mathcal H}_i` to bivariate polynomials in `(x_i, x_{>i})` yields
the reduced two-variable difference operator `\widetilde{\mathcal H}^{(i)}`. -/
theorem hahnMinorDiffOp_embedBivPoly_self {n : ℕ} (a : Fin n → ℝ) (i : Fin n)
    (p : MvPolynomial (Fin 2) ℝ) :
    hahnMinorDiffOp a i (embedBivPoly i p) =
      embedBivPoly i (hahnReducedBivDiffOp (a i) (tailParamSum a i) p) := by
  rw [hahnMinorDiffOp_apply]
  set S : Finset (Fin n) := univ.filter fun j : Fin n ↦ (i : ℕ) ≤ (j : ℕ)
  set T : Finset (Fin n) := univ.filter fun j : Fin n ↦ i < j
  have hiS : i ∈ S := by simp [S]
  have hSerase : S.erase i = T := by
    ext j; simp only [S, T, mem_erase, mem_filter, mem_univ, true_and, Fin.lt_def]; omega
  rw [← Finset.add_sum_erase S _ hiS, hSerase]
  have hfirst :
      ∑ k ∈ univ.filter (fun k : Fin n ↦ (i : ℕ) ≤ (k : ℕ) ∧ k ≠ i),
          X i * (X k + C (a k)) * (embedBivPoly i p - coordShiftExch i k (embedBivPoly i p)) =
        embedBivPoly i (X 0 * (X 1 + C (tailParamSum a i)) * (p - bivShift (-1) 1 p)) := by
    have hfilt : univ.filter (fun k : Fin n ↦ (i : ℕ) ≤ (k : ℕ) ∧ k ≠ i) = T := by
      ext k; simp only [T, mem_filter, mem_univ, true_and, Fin.lt_def]; omega
    rw [hfilt, embedBivPoly_mul, embedBivPoly_mul, embedBivPoly_add, embedBivPoly_sub,
      embedBivPoly_X_zero, embedBivPoly_X_one, embedBivPoly_C, tailCoordPoly_def,
      tailParamSum_def, map_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [coordShiftExch_embedBivPoly_self_lt (mem_filter.mp hk).2]
  have hsecond :
      ∑ j ∈ T, ∑ k ∈ univ.filter (fun k : Fin n ↦ (i : ℕ) ≤ (k : ℕ) ∧ k ≠ j),
          X j * (X k + C (a k)) * (embedBivPoly i p - coordShiftExch j k (embedBivPoly i p)) =
        embedBivPoly i (X 1 * (X 0 + C (a i)) * (p - bivShift 1 (-1) p)) := by
    rw [embedBivPoly_mul, embedBivPoly_mul, embedBivPoly_add, embedBivPoly_sub,
      embedBivPoly_X_one, embedBivPoly_X_zero, embedBivPoly_C, tailCoordPoly_def,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i < j := (mem_filter.mp hj).2
    have hi_mem : i ∈ univ.filter (fun k : Fin n ↦ (i : ℕ) ≤ (k : ℕ) ∧ k ≠ j) := by
      simp [ne_of_lt hij]
    rw [← Finset.add_sum_erase _ _ hi_mem]
    have hzero :
        ∑ k ∈ (univ.filter (fun k : Fin n ↦ (i : ℕ) ≤ (k : ℕ) ∧ k ≠ j)).erase i,
            X j * (X k + C (a k)) *
              (embedBivPoly i p - coordShiftExch j k (embedBivPoly i p)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hge : (i : ℕ) ≤ (k : ℕ) := (mem_filter.mp (mem_erase.mp hk).2).2.1
      rw [coordShiftExch_embedBivPoly_of_lt_lt hij
        (lt_of_le_of_ne hge (Ne.symm (mem_erase.mp hk).1)), sub_self, mul_zero]
    rw [hzero, add_zero, coordShiftExch_embedBivPoly_lt_self hij]
  rw [hfirst, hsecond, ← embedBivPoly_add, hahnReducedBivDiffOp_apply]

/-- For `i < r`, `\widetilde{\mathcal H}_r` annihilates every bivariate polynomial in
`(x_i, x_{>i})`. -/
theorem hahnMinorDiffOp_embedBivPoly_of_gt {n : ℕ} (a : Fin n → ℝ) {i : Fin n} {r : ℕ}
    (hir : (i : ℕ) < r) (p : MvPolynomial (Fin 2) ℝ) :
    hahnMinorDiffOp a r (embedBivPoly i p) = 0 := by
  rw [hahnMinorDiffOp_apply]
  refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun k hk ↦ ?_
  rw [coordShiftExch_embedBivPoly_of_lt_lt (hir.trans_le (mem_filter.mp hj).2)
    (hir.trans_le (mem_filter.mp hk).2.1), sub_self, mul_zero]

/-- Appendix B telescoping decomposition of `\widetilde{\mathcal H}_r - \widetilde{\mathcal H}_i`
(`r ≤ i`) on bivariate polynomials in `(x_i, x_{>i})`. -/
theorem hahnMinorDiffOp_sub_self_embedBivPoly {n : ℕ} (a : Fin n → ℝ) {i : Fin n} {r : ℕ}
    (hri : r ≤ (i : ℕ)) (p : MvPolynomial (Fin 2) ℝ) :
    hahnMinorDiffOp a r (embedBivPoly i p) - hahnMinorDiffOp a i (embedBivPoly i p) =
      subsetCoordPoly (univ.filter fun k : Fin n ↦ r ≤ (k : ℕ) ∧ (k : ℕ) < (i : ℕ)) *
        embedBivPoly i
          ((X 0 + X 1 + C (a i + tailParamSum a i)) * p -
            bivForwardOp (a i) (tailParamSum a i) p) +
      (subsetCoordPoly (univ.filter fun k : Fin n ↦ r ≤ (k : ℕ) ∧ (k : ℕ) < (i : ℕ)) +
          C (∑ k ∈ univ.filter fun k : Fin n ↦ r ≤ (k : ℕ) ∧ (k : ℕ) < (i : ℕ), a k)) *
        embedBivPoly i ((X 0 + X 1) * p - bivBackwardOp p) := by
  set M : Finset (Fin n) := univ.filter fun k : Fin n ↦ r ≤ (k : ℕ) ∧ (k : ℕ) < (i : ℕ)
  set S : Finset (Fin n) := univ.filter fun k : Fin n ↦ (i : ℕ) ≤ (k : ℕ)
  set T : Finset (Fin n) := univ.filter fun k : Fin n ↦ i < k
  let f : Fin n → Fin n → MvPolynomial (Fin n) ℝ := fun j k ↦
    X j * (X k + C (a k)) * (embedBivPoly i p - coordShiftExch j k (embedBivPoly i p))
  have hdisj : Disjoint M S := Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ by omega
  have hunion : M ∪ S = univ.filter fun k : Fin n ↦ r ≤ (k : ℕ) := by
    ext k; simp only [M, S, mem_union, mem_filter, mem_univ, true_and]; omega
  have hiS : i ∈ S := by simp [S]
  have hSerase : S.erase i = T := by
    ext k; simp only [S, T, mem_erase, mem_filter, mem_univ, true_and, Fin.lt_def]; omega
  have hHr :
      hahnMinorDiffOp a r (embedBivPoly i p) =
        subsetExchangeOp a M (embedBivPoly i p) + subsetExchangeOp a S (embedBivPoly i p) +
          (∑ j ∈ M, ∑ k ∈ S, f j k) + ∑ j ∈ S, ∑ k ∈ M, f j k := by
    rw [hahnMinorDiffOp_def, ← hunion, subsetExchangeOp_apply, Finset.sum_union hdisj]
    have h1 : ∑ j ∈ M, ∑ k ∈ (M ∪ S).erase j, f j k =
        subsetExchangeOp a M (embedBivPoly i p) + ∑ j ∈ M, ∑ k ∈ S, f j k := by
      rw [subsetExchangeOp_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjS : j ∉ S := Finset.disjoint_left.mp hdisj hj
      have herase : (M ∪ S).erase j = M.erase j ∪ S := by
        ext k; by_cases hkj : k = j <;> simp [hkj, hjS]
      rw [herase, Finset.sum_union (hdisj.mono_left (Finset.erase_subset ..))]
    have h2 : ∑ j ∈ S, ∑ k ∈ (M ∪ S).erase j, f j k =
        (∑ j ∈ S, ∑ k ∈ M, f j k) + subsetExchangeOp a S (embedBivPoly i p) := by
      rw [subsetExchangeOp_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjM : j ∉ M := Finset.disjoint_right.mp hdisj hj
      have herase : (M ∪ S).erase j = M ∪ S.erase j := by
        ext k; by_cases hkj : k = j <;> simp [hkj, hjM]
      rw [herase, Finset.sum_union (hdisj.mono_right (Finset.erase_subset ..))]
    rw [h1, h2]; ring
  have hMM : subsetExchangeOp a M (embedBivPoly i p) = 0 := by
    rw [subsetExchangeOp_apply]
    refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun k hk ↦ ?_
    rw [coordShiftExch_of_notMem_vars
      (notMem_vars_embedBivPoly_of_lt (mem_filter.mp hj).2.2 p)
      (notMem_vars_embedBivPoly_of_lt (mem_filter.mp (mem_erase.mp hk).2).2.2 p),
      sub_self, mul_zero]
  have hMS :
      (∑ j ∈ M, ∑ k ∈ S, f j k) =
        subsetCoordPoly M *
          embedBivPoly i
            ((X 0 + X 1 + C (a i + tailParamSum a i)) * p -
              bivForwardOp (a i) (tailParamSum a i) p) := by
    have hinner : ∀ j ∈ M,
        (∑ k ∈ S, f j k) =
          X j * embedBivPoly i
            ((X 0 + X 1 + C (a i + tailParamSum a i)) * p -
              bivForwardOp (a i) (tailParamSum a i) p) := by
      intro j hj
      have hji : j < i := (mem_filter.mp hj).2.2
      rw [← Finset.add_sum_erase S _ hiS, hSerase]
      have hT : (∑ k ∈ T, f j k) =
          X j * (tailCoordPoly i + C (tailParamSum a i)) *
            (embedBivPoly i p - embedBivPoly i (bivShift 0 1 p)) := by
        rw [tailCoordPoly_def, tailParamSum_def, map_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        dsimp only [f]
        rw [coordShiftExch_eq_comp, coordShiftNeg_embedBivPoly_of_gt hji,
          coordShiftPos_embedBivPoly_of_lt (mem_filter.mp hk).2]
      dsimp only [f]
      rw [coordShiftExch_eq_comp, coordShiftNeg_embedBivPoly_of_gt hji,
        coordShiftPos_embedBivPoly_self, hT, bivForwardOp_apply]
      simp only [embedBivPoly_sub, embedBivPoly_mul, embedBivPoly_add, embedBivPoly_X_zero,
        embedBivPoly_X_one, embedBivPoly_C, map_add C]; ring
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, subsetCoordPoly_def]
  have hSM :
      (∑ j ∈ S, ∑ k ∈ M, f j k) =
        (subsetCoordPoly M + C (∑ k ∈ M, a k)) *
          embedBivPoly i ((X 0 + X 1) * p - bivBackwardOp p) := by
    rw [← Finset.add_sum_erase S _ hiS, hSerase]
    have hiTerm : (∑ k ∈ M, f i k) =
        (subsetCoordPoly M + C (∑ k ∈ M, a k)) *
          (X i * (embedBivPoly i p - embedBivPoly i (bivShift (-1) 0 p))) := by
      rw [subsetCoordPoly_def, map_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      dsimp only [f]
      rw [coordShiftExch_eq_comp, coordShiftNeg_embedBivPoly_self,
        coordShiftPos_embedBivPoly_of_gt (mem_filter.mp hk).2.2]; ring
    have hTTerm : (∑ j ∈ T, ∑ k ∈ M, f j k) =
        (subsetCoordPoly M + C (∑ k ∈ M, a k)) *
          (tailCoordPoly i * (embedBivPoly i p - embedBivPoly i (bivShift 0 (-1) p))) := by
      rw [Finset.sum_comm]
      have hinner : ∀ k ∈ M, (∑ j ∈ T, f j k) =
          (X k + C (a k)) *
            (tailCoordPoly i * (embedBivPoly i p - embedBivPoly i (bivShift 0 (-1) p))) := by
        intro k hk
        have hki : k < i := (mem_filter.mp hk).2.2
        rw [tailCoordPoly_def, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        dsimp only [f]
        rw [coordShiftExch_eq_comp, coordShiftNeg_embedBivPoly_of_lt (mem_filter.mp hj).2,
          coordShiftPos_embedBivPoly_of_gt hki]; ring
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, subsetCoordPoly_def, map_sum,
        ← Finset.sum_add_distrib]
    rw [hiTerm, hTTerm, bivBackwardOp_apply]
    simp only [embedBivPoly_sub, embedBivPoly_mul, embedBivPoly_add, embedBivPoly_X_zero,
      embedBivPoly_X_one]; ring
  rw [hHr, hMM, zero_add, hMS, hSM, hahnMinorDiffOp_def]; ring

/-- Appendix B telescoping decomposition of `\widetilde{\mathcal H}_0` on bivariate polynomials
in `(x_i, x_{>i})`. -/
theorem hahnBirthDeathDiffOp_embedBivPoly {n : ℕ} (a : Fin n → ℝ) (b N : ℝ) (i : Fin n)
    (p : MvPolynomial (Fin 2) ℝ) :
    hahnBirthDeathDiffOp a b N (embedBivPoly i p) =
      (C N - totalCoordPoly n) *
        embedBivPoly i
          ((X 0 + X 1 + C (a i + tailParamSum a i)) * p -
            bivForwardOp (a i) (tailParamSum a i) p) +
      (C N - totalCoordPoly n + C b) *
        embedBivPoly i ((X 0 + X 1) * p - bivBackwardOp p) := by
  rw [hahnBirthDeathDiffOp_apply]
  set L : Finset (Fin n) := univ.filter fun j : Fin n ↦ j < i
  set S : Finset (Fin n) := univ.filter fun j : Fin n ↦ (i : ℕ) ≤ (j : ℕ)
  set T : Finset (Fin n) := univ.filter fun j : Fin n ↦ i < j
  have hdisj : Disjoint L S := Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ by
    rw [Fin.lt_def] at h1; omega
  have hunion : L ∪ S = univ := by
    ext j; simp only [L, S, mem_union, mem_filter, mem_univ, true_and, Fin.lt_def]
    exact iff_true_intro (lt_or_ge (j : ℕ) (i : ℕ))
  have hiS : i ∈ S := by simp [S]
  have hSerase : S.erase i = T := by
    ext j; simp only [S, T, mem_erase, mem_filter, mem_univ, true_and, Fin.lt_def]; omega
  rw [← hunion, Finset.sum_union hdisj, ← Finset.add_sum_erase S _ hiS, hSerase]
  have hL :
      ∑ j ∈ L,
          (hahnBirthPoly a N j * (embedBivPoly i p - coordShiftPos j (embedBivPoly i p)) +
            hahnDeathPoly b N j * (embedBivPoly i p - coordShiftNeg j (embedBivPoly i p))) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : j < i := (mem_filter.mp hj).2
    rw [coordShiftPos_embedBivPoly_of_gt hji, coordShiftNeg_embedBivPoly_of_gt hji]; ring
  have hiTerm :
      hahnBirthPoly a N i * (embedBivPoly i p - coordShiftPos i (embedBivPoly i p)) +
          hahnDeathPoly b N i * (embedBivPoly i p - coordShiftNeg i (embedBivPoly i p)) =
        (C N - totalCoordPoly n) * (X i + C (a i)) *
            (embedBivPoly i p - embedBivPoly i (bivShift 1 0 p)) +
          (C N - totalCoordPoly n + C b) * X i *
            (embedBivPoly i p - embedBivPoly i (bivShift (-1) 0 p)) := by
    rw [coordShiftPos_embedBivPoly_self, coordShiftNeg_embedBivPoly_self,
      hahnBirthPoly_def, hahnDeathPoly_def]; ring
  have hTTerm :
      ∑ j ∈ T,
          (hahnBirthPoly a N j * (embedBivPoly i p - coordShiftPos j (embedBivPoly i p)) +
            hahnDeathPoly b N j * (embedBivPoly i p - coordShiftNeg j (embedBivPoly i p))) =
        (C N - totalCoordPoly n) * (tailCoordPoly i + C (tailParamSum a i)) *
            (embedBivPoly i p - embedBivPoly i (bivShift 0 1 p)) +
          (C N - totalCoordPoly n + C b) * tailCoordPoly i *
            (embedBivPoly i p - embedBivPoly i (bivShift 0 (-1) p)) := by
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [tailCoordPoly_def, tailParamSum_def, map_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [coordShiftPos_embedBivPoly_of_lt (mem_filter.mp hj).2, hahnBirthPoly_def]
    · rw [tailCoordPoly_def, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [coordShiftNeg_embedBivPoly_of_lt (mem_filter.mp hj).2, hahnDeathPoly_def]; ring
  rw [hL, zero_add, hiTerm, hTTerm, bivForwardOp_apply, bivBackwardOp_apply]
  simp only [embedBivPoly_sub, embedBivPoly_mul, embedBivPoly_add, embedBivPoly_X_zero,
    embedBivPoly_X_one, embedBivPoly_C, map_add C]; ring

end ReducedOperator

/-! ### 5. Eigenvalue Theorem for Multivariate Type-Two Hahn Polynomials -/

section EigenvalueTheorem

private lemma embedBivPoly_forward_residual {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (m : ℕ) :
    embedBivPoly i
        ((X 0 + X 1 + C (a i + tailParamSum a i)) *
            hahnTypeTwoBivPoly (a i) (tailParamSum a i) m -
          bivForwardOp (a i) (tailParamSum a i)
            (hahnTypeTwoBivPoly (a i) (tailParamSum a i) m)) =
      -(C (m : ℝ) * typeTwoHahnPoly a i m) := by
  rw [hahnTypeTwoBivPoly_forward_recursion]
  have hpoly :
      (X 0 + X 1 + C (a i + tailParamSum a i)) *
          hahnTypeTwoBivPoly (a i) (tailParamSum a i) m -
        (X 0 + X 1 + C (a i + tailParamSum a i + (m : ℝ))) *
          hahnTypeTwoBivPoly (a i) (tailParamSum a i) m =
        -(C (m : ℝ) * hahnTypeTwoBivPoly (a i) (tailParamSum a i) m) := by
    simp only [map_add]; ring
  rw [hpoly, embedBivPoly_neg, embedBivPoly_mul, embedBivPoly_C, typeTwoHahnPoly_def]

private lemma embedBivPoly_backward_residual {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (m : ℕ) :
    embedBivPoly i
        ((X 0 + X 1) * hahnTypeTwoBivPoly (a i) (tailParamSum a i) m -
          bivBackwardOp (hahnTypeTwoBivPoly (a i) (tailParamSum a i) m)) =
      C (m : ℝ) * typeTwoHahnPoly a i m := by
  rw [hahnTypeTwoBivPoly_backward_recursion]
  have hpoly :
      (X 0 + X 1) * hahnTypeTwoBivPoly (a i) (tailParamSum a i) m -
        (X 0 + X 1 - C (m : ℝ)) * hahnTypeTwoBivPoly (a i) (tailParamSum a i) m =
        C (m : ℝ) * hahnTypeTwoBivPoly (a i) (tailParamSum a i) m := by ring
  rw [hpoly, embedBivPoly_mul, embedBivPoly_C, typeTwoHahnPoly_def]

/-- Eigenrelation `\widetilde{\mathcal H}_i \mathcal{P}_m^{(i)} = m(m + a_i + a_{>i} - 1)
\mathcal{P}_m^{(i)}`. -/
theorem hahnMinorDiffOp_typeTwoHahnPoly_self {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (m : ℕ) :
    hahnMinorDiffOp a i (typeTwoHahnPoly a i m) =
      ((m : ℝ) * ((m : ℝ) + a i + tailParamSum a i - 1)) • typeTwoHahnPoly a i m := by
  rw [typeTwoHahnPoly_def, hahnMinorDiffOp_embedBivPoly_self,
    hahnReducedBivDiffOp_hahnTypeTwoBivPoly, embedBivPoly_smul]

/-- Zero-mode relation `\widetilde{\mathcal H}_r \mathcal{P}_m^{(i)} = 0` for `i < r`. -/
theorem hahnMinorDiffOp_typeTwoHahnPoly_of_gt {n : ℕ} (a : Fin n → ℝ) {i : Fin n} {r : ℕ}
    (hir : (i : ℕ) < r) (m : ℕ) :
    hahnMinorDiffOp a r (typeTwoHahnPoly a i m) = 0 :=
  hahnMinorDiffOp_embedBivPoly_of_gt a hir _

/-- Eigenrelation `\widetilde{\mathcal H}_r \mathcal{P}_m^{(i)} = m(m + a_r + \cdots + a_n - 1)
\mathcal{P}_m^{(i)}` for `r ≤ i`. -/
theorem hahnMinorDiffOp_typeTwoHahnPoly_of_le {n : ℕ} (a : Fin n → ℝ) {i : Fin n} {r : ℕ}
    (hri : r ≤ (i : ℕ)) (m : ℕ) :
    hahnMinorDiffOp a r (typeTwoHahnPoly a i m) =
      ((m : ℝ) * ((m : ℝ) + ∑ j ∈ univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ)), a j - 1)) •
        typeTwoHahnPoly a i m := by
  set M : Finset (Fin n) := univ.filter fun k : Fin n ↦ r ≤ (k : ℕ) ∧ (k : ℕ) < (i : ℕ)
  set S : Finset (Fin n) := univ.filter fun k : Fin n ↦ (i : ℕ) ≤ (k : ℕ)
  set T : Finset (Fin n) := univ.filter fun k : Fin n ↦ i < k
  have hsub := hahnMinorDiffOp_sub_self_embedBivPoly a hri
    (hahnTypeTwoBivPoly (a i) (tailParamSum a i) m)
  rw [← typeTwoHahnPoly_def, embedBivPoly_forward_residual, embedBivPoly_backward_residual] at hsub
  have hdiff :
      hahnMinorDiffOp a r (typeTwoHahnPoly a i m) - hahnMinorDiffOp a i (typeTwoHahnPoly a i m) =
        ((m : ℝ) * ∑ k ∈ M, a k) • typeTwoHahnPoly a i m := by
    rw [hsub, Algebra.smul_def, algebraMap_eq, map_mul C]; ring
  have hsum_split :
      (∑ k ∈ M, a k) + (a i + tailParamSum a i) =
        ∑ j ∈ univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ)), a j := by
    have hdisj : Disjoint M S := Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ by omega
    have hunion : M ∪ S = univ.filter fun k : Fin n ↦ r ≤ (k : ℕ) := by
      ext k; simp only [M, S, mem_union, mem_filter, mem_univ, true_and]; omega
    have hiS : i ∈ S := by simp [S]
    have hSerase : S.erase i = T := by
      ext k; simp only [S, T, mem_erase, mem_filter, mem_univ, true_and, Fin.lt_def]; omega
    rw [← hunion, Finset.sum_union hdisj, ← Finset.add_sum_erase S _ hiS, hSerase,
      tailParamSum_def]
  rw [eq_add_of_sub_eq hdiff, hahnMinorDiffOp_typeTwoHahnPoly_self, ← add_smul]
  congr 1; linear_combination (m : ℝ) * hsum_split

/-- Action of the birth-death difference operator `\widetilde{\mathcal H}_0` on
`typeTwoHahnPoly a i m`. -/
theorem hahnBirthDeathDiffOp_typeTwoHahnPoly {n : ℕ} (a : Fin n → ℝ) (b N : ℝ) (i : Fin n)
    (m : ℕ) :
    hahnBirthDeathDiffOp a b N (typeTwoHahnPoly a i m) =
      ((m : ℝ) * b) • typeTwoHahnPoly a i m := by
  rw [typeTwoHahnPoly_def, hahnBirthDeathDiffOp_embedBivPoly, embedBivPoly_forward_residual,
    embedBivPoly_backward_residual, ← typeTwoHahnPoly_def, Algebra.smul_def, algebraMap_eq,
    map_mul C]; ring

/-- Eigenrelation `\widetilde{\mathcal H}_T \mathcal{P}_m^{(i)} = m(m + |a| + b - 1)
\mathcal{P}_m^{(i)}`. -/
theorem hahnTotalDiffOp_typeTwoHahnPoly {n : ℕ} (a : Fin n → ℝ) (b N : ℝ) (i : Fin n) (m : ℕ) :
    hahnTotalDiffOp a b N (typeTwoHahnPoly a i m) =
      ((m : ℝ) * ((m : ℝ) + ∑ j : Fin n, a j + b - 1)) • typeTwoHahnPoly a i m := by
  rw [hahnTotalDiffOp_apply, hahnBirthDeathDiffOp_typeTwoHahnPoly,
    hahnMinorDiffOp_typeTwoHahnPoly_of_le a (Nat.zero_le _) m, ← add_smul]
  have huniv : (univ.filter fun j : Fin n ↦ 0 ≤ (j : ℕ)) = univ := by ext j; simp
  rw [huniv]; congr 1; ring

/-- Eigenrelation `\widetilde{\mathcal H}_i t_i = (a_i + a_{>i}) t_i`. -/
theorem hahnMinorDiffOp_typeTwoDegOnePoly_self {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    hahnMinorDiffOp a i (typeTwoDegOnePoly a i) =
      (a i + tailParamSum a i) • typeTwoDegOnePoly a i := by
  rw [typeTwoDegOnePoly_eq_neg_typeTwoHahnPoly_one, map_neg,
    hahnMinorDiffOp_typeTwoHahnPoly_self, smul_neg]
  congr 2; norm_num; ring

/-- Eigenrelation `\widetilde{\mathcal H}_T t_i = (|a| + b) t_i`. -/
theorem hahnTotalDiffOp_typeTwoDegOnePoly {n : ℕ} (a : Fin n → ℝ) (b N : ℝ) (i : Fin n) :
    hahnTotalDiffOp a b N (typeTwoDegOnePoly a i) =
      (∑ j : Fin n, a j + b) • typeTwoDegOnePoly a i := by
  rw [typeTwoDegOnePoly_eq_neg_typeTwoHahnPoly_one, map_neg,
    hahnTotalDiffOp_typeTwoHahnPoly, smul_neg]
  congr 2; norm_num; ring

/-- Zero-mode relation `\widetilde{\mathcal H}_r t_i = 0` for `i < r`. -/
theorem hahnMinorDiffOp_typeTwoDegOnePoly_of_gt {n : ℕ} (a : Fin n → ℝ) {i : Fin n} {r : ℕ}
    (hir : (i : ℕ) < r) :
    hahnMinorDiffOp a r (typeTwoDegOnePoly a i) = 0 := by
  rw [typeTwoDegOnePoly_eq_neg_typeTwoHahnPoly_one, map_neg,
    hahnMinorDiffOp_typeTwoHahnPoly_of_gt a hir 1, neg_zero]

end EigenvalueTheorem

end Papers.arxiv_2305_09170
