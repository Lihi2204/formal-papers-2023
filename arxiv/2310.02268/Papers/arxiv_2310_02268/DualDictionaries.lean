module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick T. Perkins, Xiang Gao, "Dual
   Dictionaries in Linear Programming", arXiv:2310.02268v1, https://arxiv.org/abs/2310.02268v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02268.OrthogonalSubspaces
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Primal–Dual Dictionary Bijection via Orthogonal Subspaces

Formalization of Section 3 (`main.tex:177–226`), the main dictionary bijection (`main.tex:118–125`),
and Example 1 (`main.tex:71–107`) of Patrick T. Perkins and Xiang Gao, *Dual Dictionaries in Linear
Programming* (`arXiv:2310.02268v1`, math.OC, 2023):

1. **Dictionary homogeneous matrix** `dictHomogMatrix D` (`[[0ᵀ, Q, I, -p], [1, -qᵀ, 0, -z*]]`)
   and row-space characterization `isDualDictSol_dual_iff_mem_rowSpace_dictHomogMatrix`
   (`main.tex:179–185`).
2. **Invertible lower-triangular row-operation factorization**
   `basisRowOpMatrix A₀ c P * permutedHomogMatrix A₀ b c P` equals
   `dictHomogMatrix (primalDictOfPartition A₀ b c P)`, giving row-space invariance
   `rowSpace_dictHomogMatrix_eq_permuted` (`main.tex:195–224`).
3. **Column permutation equivalence & main theorem** (`main.tex:118–125`, `main.tex:225`):
   `isFullDualDictSol_dual_iff_mem_rowSpace`, `isFullDualDictSol_dual_iff_initial`, and
   `isFullDualDictSol_dual_and_nonneg_iff_isMaxDualFeasible`.
4. **Worked pivot example** (`main.tex:71–107`): `example1A₀`, `example1b`, `example1c`,
   `example1PivotPartition`, and verification of both initial and pivoted primal/dual
   dictionaries.

## Main declarations

- `Papers.arxiv_2310_02268.dictHomogVec`, `Papers.arxiv_2310_02268.dictHomogMatrix`,
  `Papers.arxiv_2310_02268.isDualDictSol_dual_iff_mem_rowSpace_dictHomogMatrix`.
- `Papers.arxiv_2310_02268.basisRowOpMatrix`, `Papers.arxiv_2310_02268.permutedHomogMatrix`,
  `Papers.arxiv_2310_02268.basisRowOpMatrix_mul_permutedHomogMatrix`,
  `Papers.arxiv_2310_02268.rowSpace_dictHomogMatrix_eq_permuted`.
- `Papers.arxiv_2310_02268.isFullDualDictSol_dual_iff_mem_rowSpace`,
  `Papers.arxiv_2310_02268.isFullDualDictSol_dual_iff_initial`,
  `Papers.arxiv_2310_02268.isFullDualDictSol_dual_and_nonneg_iff_isMaxDualFeasible`.
- `Papers.arxiv_2310_02268.example1_initial_primalDict`,
  `Papers.arxiv_2310_02268.example1_initial_dualDict`,
  `Papers.arxiv_2310_02268.example1_pivot_primalDict`,
  `Papers.arxiv_2310_02268.example1_pivot_dualDict`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2310.02268v1`):
- Section 1 (`main.tex:71–107`), Example 1: `example1A₀`, `example1b`, `example1c`,
  `example1PivotPartition`, `example1_initial_primalDict`, `example1_initial_dualDict`,
  `example1_pivot_primalDict`, `example1_pivot_dualDict`.
- Section 1 (`main.tex:118–125`) & Section 3 (`main.tex:179–225`):
  `dictHomogVec`, `dictHomogMatrix`, `isDualDictSol_dual_iff_mem_rowSpace_dictHomogMatrix`,
  `basisRowOpMatrix`, `permutedHomogMatrix`, `basisRowOpMatrix_mul_permutedHomogMatrix`,
  `isFullDualDictSol_dual_iff_mem_rowSpace`, `isFullDualDictSol_dual_iff_initial`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2310_02268

/-! ### Dictionary homogeneous matrix and row-space characterization (`main.tex:179–185`) -/

section DictHomog
variable {B N R : Type*}

/-- Homogeneous vector `[y₀, y_N, y_B, w]` in `Unit ⊕ (N ⊕ B) ⊕ Unit → R`. -/
def dictHomogVec (y₀ : R) (yN : N → R) (yB : B → R) (w : R) :
    Unit ⊕ (N ⊕ B) ⊕ Unit → R :=
  Sum.elim (fun _ ↦ y₀) (Sum.elim (Sum.elim yN yB) (fun _ ↦ w))

@[simp] lemma dictHomogVec_inl (y₀ : R) (yN : N → R) (yB : B → R) (w : R) (u : Unit) :
    dictHomogVec y₀ yN yB w (.inl u) = y₀ := by
  rw [dictHomogVec, Sum.elim_inl]

@[simp] lemma dictHomogVec_inr_inl_inl (y₀ : R) (yN : N → R) (yB : B → R) (w : R) (j : N) :
    dictHomogVec y₀ yN yB w (.inr (.inl (.inl j))) = yN j := by
  rw [dictHomogVec, Sum.elim_inr, Sum.elim_inl, Sum.elim_inl]

@[simp] lemma dictHomogVec_inr_inl_inr (y₀ : R) (yN : N → R) (yB : B → R) (w : R) (k : B) :
    dictHomogVec y₀ yN yB w (.inr (.inl (.inr k))) = yB k := by
  rw [dictHomogVec, Sum.elim_inr, Sum.elim_inl, Sum.elim_inr]

@[simp] lemma dictHomogVec_inr_inr (y₀ : R) (yN : N → R) (yB : B → R) (w : R) (u : Unit) :
    dictHomogVec y₀ yN yB w (.inr (.inr u)) = w := by
  rw [dictHomogVec, Sum.elim_inr, Sum.elim_inr]

/-- The homogeneous `(B + 1) × (N + B + 2)` matrix associated to a primal dictionary `D`:
`[[0ᵀ, Q, I, -p], [1, -qᵀ, 0, -z*]]` (`main.tex:181–184`). -/
def dictHomogMatrix [DecidableEq B] [CommRing R] (D : PrimalDictionary B N R) :
    Matrix (B ⊕ Unit) (Unit ⊕ (N ⊕ B) ⊕ Unit) R
  | .inl _, .inl _ => 0
  | .inl k, .inr (.inl (.inl j)) => D.Q k j
  | .inl k, .inr (.inl (.inr k')) => (1 : Matrix B B R) k k'
  | .inl k, .inr (.inr _) => -D.p k
  | .inr _, .inl _ => 1
  | .inr _, .inr (.inl (.inl j)) => -D.q j
  | .inr _, .inr (.inl (.inr _)) => 0
  | .inr _, .inr (.inr _) => -D.zStar

@[simp] lemma dictHomogMatrix_inl_inl [DecidableEq B] [CommRing R]
    (D : PrimalDictionary B N R) (k : B) (u : Unit) :
    dictHomogMatrix D (.inl k) (.inl u) = 0 := by
  rw [dictHomogMatrix]

@[simp] lemma dictHomogMatrix_inl_inr_inl_inl [DecidableEq B] [CommRing R]
    (D : PrimalDictionary B N R) (k : B) (j : N) :
    dictHomogMatrix D (.inl k) (.inr (.inl (.inl j))) = D.Q k j := by
  rw [dictHomogMatrix]

@[simp] lemma dictHomogMatrix_inl_inr_inl_inr [DecidableEq B] [CommRing R]
    (D : PrimalDictionary B N R) (k k' : B) :
    dictHomogMatrix D (.inl k) (.inr (.inl (.inr k'))) = (1 : Matrix B B R) k k' := by
  rw [dictHomogMatrix]

@[simp] lemma dictHomogMatrix_inl_inr_inr [DecidableEq B] [CommRing R]
    (D : PrimalDictionary B N R) (k : B) (u : Unit) :
    dictHomogMatrix D (.inl k) (.inr (.inr u)) = -D.p k := by
  rw [dictHomogMatrix]

@[simp] lemma dictHomogMatrix_inr_inl [DecidableEq B] [CommRing R]
    (D : PrimalDictionary B N R) (u₁ u₂ : Unit) :
    dictHomogMatrix D (.inr u₁) (.inl u₂) = 1 := by
  rw [dictHomogMatrix]

@[simp] lemma dictHomogMatrix_inr_inr_inl_inl [DecidableEq B] [CommRing R]
    (D : PrimalDictionary B N R) (u : Unit) (j : N) :
    dictHomogMatrix D (.inr u) (.inr (.inl (.inl j))) = -D.q j := by
  rw [dictHomogMatrix]

@[simp] lemma dictHomogMatrix_inr_inr_inl_inr [DecidableEq B] [CommRing R]
    (D : PrimalDictionary B N R) (u : Unit) (k : B) :
    dictHomogMatrix D (.inr u) (.inr (.inl (.inr k))) = 0 := by
  rw [dictHomogMatrix]

@[simp] lemma dictHomogMatrix_inr_inr_inr [DecidableEq B] [CommRing R]
    (D : PrimalDictionary B N R) (u₁ u₂ : Unit) :
    dictHomogMatrix D (.inr u₁) (.inr (.inr u₂)) = -D.zStar := by
  rw [dictHomogMatrix]

/-- Explicit formula for `[vᵀ, v₀] * dictHomogMatrix D`. -/
theorem dictHomogMatrix_transpose_mulVec [Fintype B] [DecidableEq B] [CommRing R]
    (D : PrimalDictionary B N R) (v : B → R) (v₀ : R) :
    (dictHomogMatrix D)ᵀ *ᵥ Sum.elim v (fun _ ↦ v₀) =
      dictHomogVec v₀ (D.Qᵀ *ᵥ v - v₀ • D.q) v (-(v ⬝ᵥ D.p) - v₀ * D.zStar) := by
  ext (_ | (j | k) | _)
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg, mul_comm]
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply, eq_comm]
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg, mul_comm]

/-- Row-space characterization of dual dictionary solutions (`main.tex:179–185`):
`(y_B, y_N, w)` solves `D.dual` (Equation (1.4)) if and only if
`[1, y_N, y_B, w] ∈ rowSpace (dictHomogMatrix D)`. -/
theorem isDualDictSol_dual_iff_mem_rowSpace_dictHomogMatrix [Fintype B] [DecidableEq B]
    [CommRing R] (D : PrimalDictionary B N R) (yB : B → R) (yN : N → R) (w : R) :
    IsDualDictSol D.dual yB yN w ↔
      dictHomogVec 1 yN yB w ∈ rowSpace (dictHomogMatrix D) := by
  rw [isDualDictSol_dual_iff, mem_rowSpace_iff]
  refine ⟨fun ⟨hyN, hw⟩ ↦ ⟨Sum.elim yB (fun _ ↦ 1), ?_⟩, fun ⟨u, hu⟩ ↦ ?_⟩
  · rw [dictHomogMatrix_transpose_mulVec, one_smul, one_mul, hyN, hw]
    ext (_ | (j | k) | _)
    · simp
    · simp [sub_eq_neg_add]
    · simp
    · simp [dotProduct_comm, sub_eq_add_neg, add_comm]
  · have hvec : u ∘ Sum.inl = yB ∧ u (.inr ()) = 1 := by
      refine ⟨?_, ?_⟩
      · ext k
        have hk := congr_fun hu (.inr (.inl (.inr k)))
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
          dictHomogMatrix_inl_inr_inl_inr, Matrix.one_apply, dictHomogMatrix_inr_inr_inl_inr,
          dictHomogVec_inr_inl_inr] at hk
        simpa [eq_comm] using hk
      · have h0 := congr_fun hu (.inl ())
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
          dictHomogMatrix_inl_inl, zero_mul, Finset.sum_const_zero, dictHomogMatrix_inr_inl,
          one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, zero_add,
          dictHomogVec_inl] at h0
        exact h0
    have hu_eq : u = Sum.elim yB (fun _ ↦ 1) := by
      ext (k | _)
      · exact congr_fun hvec.1 k
      · exact hvec.2
    rw [hu_eq, dictHomogMatrix_transpose_mulVec, one_smul, one_mul] at hu
    refine ⟨?_, ?_⟩
    · ext j
      have hj := congr_fun hu (.inr (.inl (.inl j)))
      simp only [dictHomogVec_inr_inl_inl, Pi.sub_apply] at hj
      rw [← hj, Pi.add_apply, Pi.neg_apply, sub_eq_neg_add]
    · have hw' := congr_fun hu (.inr (.inr ()))
      simp only [dictHomogVec_inr_inr] at hw'
      rw [← hw', dotProduct_comm]
      ring

end DictHomog

/-! ### Invertible row-operation factorization and column permutation (`main.tex:195–225`) -/

section Factorization
variable {m n N R : Type*}

/-- Invertible lower-triangular row-operation matrix
`L = [[A_B⁻¹, 0ᵀ], [c_Bᵀ A_B⁻¹, 1]]` (`main.tex:202–205`, `main.tex:218–221`). -/
noncomputable def basisRowOpMatrix [Fintype m] [DecidableEq m] [CommRing R]
    (A₀ : Matrix m n R) (c : n → R) (P : BasisPartition A₀ N) :
    Matrix (m ⊕ Unit) (m ⊕ Unit) R
  | .inl i, .inl k => (basisMatrix P)⁻¹ i k
  | .inl _, .inr _ => 0
  | .inr _, .inl k => (((basisMatrix P)⁻¹)ᵀ *ᵥ basicPart P (extCost c)) k
  | .inr _, .inr _ => 1

/-- Explicit two-sided inverse `[[A_B, 0ᵀ], [-c_Bᵀ, 1]]` of `basisRowOpMatrix A₀ c P`. -/
def basisRowOpInvMatrix [Fintype m] [DecidableEq m] [CommRing R]
    (A₀ : Matrix m n R) (c : n → R) (P : BasisPartition A₀ N) :
    Matrix (m ⊕ Unit) (m ⊕ Unit) R
  | .inl i, .inl k => basisMatrix P i k
  | .inl _, .inr _ => 0
  | .inr _, .inl k => -basicPart P (extCost c) k
  | .inr _, .inr _ => 1

private lemma basisRowOpInvMatrix_mul_basisRowOpMatrix [Fintype m] [DecidableEq m] [CommRing R]
    (A₀ : Matrix m n R) (c : n → R) (P : BasisPartition A₀ N) :
    basisRowOpInvMatrix A₀ c P * basisRowOpMatrix A₀ c P = 1 := by
  have hunit : IsUnit (basisMatrix P).det := P.isUnit_basisMatrix_det
  ext (i | _) (k | _)
  · have hmul : (basisMatrix P * (basisMatrix P)⁻¹) i k = (1 : Matrix m m R) i k := by
      rw [Matrix.mul_nonsing_inv _ hunit]
    simp only [Matrix.mul_apply] at hmul
    simpa [basisRowOpInvMatrix, basisRowOpMatrix, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.one_apply] using hmul
  · simp [basisRowOpInvMatrix, basisRowOpMatrix, Matrix.mul_apply, Fintype.sum_sum_type]
  · have hrow :
        ∑ x : m, (-basicPart P (extCost c) x) * (basisMatrix P)⁻¹ x k +
          (((basisMatrix P)⁻¹)ᵀ *ᵥ basicPart P (extCost c)) k = 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, neg_mul, Finset.sum_neg_distrib]
      rw [neg_add_eq_zero]
      refine Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    simpa [basisRowOpInvMatrix, basisRowOpMatrix, Matrix.mul_apply, Fintype.sum_sum_type] using hrow
  · simp [basisRowOpInvMatrix, basisRowOpMatrix, Matrix.mul_apply, Fintype.sum_sum_type]

/-- `basisRowOpMatrix A₀ c P` has unit determinant (`main.tex:217–223`). -/
theorem isUnit_basisRowOpMatrix_det [Fintype m] [DecidableEq m] [CommRing R]
    (A₀ : Matrix m n R) (c : n → R) (P : BasisPartition A₀ N) :
    IsUnit (basisRowOpMatrix A₀ c P).det := by
  have hmul := congr_arg Matrix.det (basisRowOpInvMatrix_mul_basisRowOpMatrix A₀ c P)
  rw [Matrix.det_mul, Matrix.det_one] at hmul
  exact isUnit_iff_exists_inv.mpr ⟨(basisRowOpInvMatrix A₀ c P).det, by rwa [mul_comm]⟩

/-- Column-permuted homogeneous matrix
`R_P = [[0ᵀ, A_N, A_B, -b], [1, -c_Nᵀ, -c_Bᵀ, 0]]` (`main.tex:206–209`). -/
def permutedHomogMatrix [Fintype m] [DecidableEq m] [CommRing R]
    (A₀ : Matrix m n R) (b : m → R) (c : n → R) (P : BasisPartition A₀ N) :
    Matrix (m ⊕ Unit) (Unit ⊕ (N ⊕ m) ⊕ Unit) R
  | .inl _, .inl _ => 0
  | .inl i, .inr (.inl (.inl j)) => nonbasisMatrix P i j
  | .inl i, .inr (.inl (.inr k)) => basisMatrix P i k
  | .inl i, .inr (.inr _) => -b i
  | .inr _, .inl _ => 1
  | .inr _, .inr (.inl (.inl j)) => -nonbasicPart P (extCost c) j
  | .inr _, .inr (.inl (.inr k)) => -basicPart P (extCost c) k
  | .inr _, .inr (.inr _) => 0

/-- Matrix factorization identity (`main.tex:202–215`):
`basisRowOpMatrix A₀ c P * permutedHomogMatrix A₀ b c P` equals
`dictHomogMatrix (primalDictOfPartition A₀ b c P)`. -/
theorem basisRowOpMatrix_mul_permutedHomogMatrix [Fintype m] [DecidableEq m]
    [CommRing R] (A₀ : Matrix m n R) (b : m → R) (c : n → R) (P : BasisPartition A₀ N) :
    basisRowOpMatrix A₀ c P * permutedHomogMatrix A₀ b c P =
      dictHomogMatrix (primalDictOfPartition A₀ b c P) := by
  have hunit : IsUnit (basisMatrix P).det := P.isUnit_basisMatrix_det
  ext (i | _) (_ | (j | k) | _)
  · simp [basisRowOpMatrix, permutedHomogMatrix, dictHomogMatrix, Matrix.mul_apply,
      Fintype.sum_sum_type]
  · simp [basisRowOpMatrix, permutedHomogMatrix, dictHomogMatrix, primalDictOfPartition_Q,
      Matrix.mul_apply, Fintype.sum_sum_type]
  · have hblk :
        ∑ x : m, (basisMatrix P)⁻¹ i x * basisMatrix P x k = (1 : Matrix m m R) i k := by
      rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hunit]
    simpa [basisRowOpMatrix, permutedHomogMatrix, dictHomogMatrix, Matrix.mul_apply,
      Fintype.sum_sum_type] using hblk
  · simp [basisRowOpMatrix, permutedHomogMatrix, dictHomogMatrix, primalDictOfPartition_p,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  · simp [basisRowOpMatrix, permutedHomogMatrix, dictHomogMatrix, Matrix.mul_apply,
      Fintype.sum_sum_type]
  · have hq :
        ∑ x : m, (((basisMatrix P)⁻¹)ᵀ *ᵥ basicPart P (extCost c)) x * nonbasisMatrix P x j -
          nonbasicPart P (extCost c) j =
          -(primalDictOfPartition A₀ b c P).q j := by
      rw [primalDictOfPartition_q, Pi.sub_apply, neg_sub]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sub_eq_add_neg, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    simpa [basisRowOpMatrix, permutedHomogMatrix, dictHomogMatrix, Matrix.mul_apply,
      Fintype.sum_sum_type, sub_eq_add_neg] using hq
  · have hzero :
        ∑ x : m, (((basisMatrix P)⁻¹)ᵀ *ᵥ basicPart P (extCost c)) x * basisMatrix P x k -
          basicPart P (extCost c) k = 0 := by
      have h1 :
          ∑ x : m, (((basisMatrix P)⁻¹)ᵀ *ᵥ basicPart P (extCost c)) x * basisMatrix P x k =
            ∑ y : m, basicPart P (extCost c) y *
              ∑ x : m, (basisMatrix P)⁻¹ y x * basisMatrix P x k := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        ring
      have h2 :
          ∑ y : m, basicPart P (extCost c) y *
            ∑ x : m, (basisMatrix P)⁻¹ y x * basisMatrix P x k =
            basicPart P (extCost c) k := by
        have hmul : ∀ y, ∑ x : m, (basisMatrix P)⁻¹ y x * basisMatrix P x k =
            (1 : Matrix m m R) y k := fun y ↦ by
          rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hunit]
        simp_rw [hmul]
        simp [Matrix.one_apply, eq_comm]
      rw [h1, h2, sub_self]
    simpa [basisRowOpMatrix, permutedHomogMatrix, dictHomogMatrix, Matrix.mul_apply,
      Fintype.sum_sum_type, sub_eq_add_neg] using hzero
  · have hz :
        ∑ x : m, (((basisMatrix P)⁻¹)ᵀ *ᵥ basicPart P (extCost c)) x * (-b x) =
          -(primalDictOfPartition A₀ b c P).zStar := by
      rw [primalDictOfPartition_zStar]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_neg, Finset.sum_neg_distrib,
        Finset.sum_mul, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    simpa [basisRowOpMatrix, permutedHomogMatrix, dictHomogMatrix, Matrix.mul_apply,
      Fintype.sum_sum_type] using hz

/-- Row-space equality between `dictHomogMatrix (primalDictOfPartition A₀ b c P)` and
`permutedHomogMatrix A₀ b c P` (`main.tex:198–215`). -/
theorem rowSpace_dictHomogMatrix_eq_permuted [Fintype m] [DecidableEq m]
    [CommRing R] (A₀ : Matrix m n R) (b : m → R) (c : n → R) (P : BasisPartition A₀ N) :
    rowSpace (dictHomogMatrix (primalDictOfPartition A₀ b c P)) =
      rowSpace (permutedHomogMatrix A₀ b c P) := by
  rw [← basisRowOpMatrix_mul_permutedHomogMatrix]
  exact rowSpace_mul_eq_of_isUnit_det (isUnit_basisRowOpMatrix_det A₀ c P) _

/-- Column permutation `(Unit ⊕ (N ⊕ m) ⊕ Unit) ≃ (Unit ⊕ (n ⊕ m) ⊕ Unit)` mapping nonbasic
indices `N` and basic indices `m` to their positions in `n ⊕ m` via `P.equiv`. -/
def partitionColEquiv [Fintype m] [DecidableEq m] [CommRing R]
    {A₀ : Matrix m n R} (P : BasisPartition A₀ N) :
    (Unit ⊕ (N ⊕ m) ⊕ Unit) ≃ (Unit ⊕ (n ⊕ m) ⊕ Unit) :=
  Equiv.sumCongr (Equiv.refl Unit)
    (Equiv.sumCongr ((Equiv.sumComm N m).trans P.equiv) (Equiv.refl Unit))

/-- `permutedHomogMatrix A₀ b c P` is obtained from `homogMatrix A₀ b c` by permuting columns
along `partitionColEquiv P`. -/
theorem permutedHomogMatrix_eq_submatrix [Fintype m] [DecidableEq m] [CommRing R]
    (A₀ : Matrix m n R) (b : m → R) (c : n → R) (P : BasisPartition A₀ N) :
    permutedHomogMatrix A₀ b c P =
      (homogMatrix A₀ b c).submatrix id (partitionColEquiv P) := by
  ext (i | _) (_ | (j | k) | _) <;>
    simp [permutedHomogMatrix, partitionColEquiv]

/-- Precomposing `dictHomogVec y₀ (nonbasicPart P y) (basicPart P y) w` with
`(partitionColEquiv P).symm` recovers `homogVec y₀ y w`. -/
theorem dictHomogVec_comp_partitionColEquiv_symm [Fintype m] [DecidableEq m] [CommRing R]
    {A₀ : Matrix m n R} (P : BasisPartition A₀ N) (y₀ : R) (y : n ⊕ m → R) (w : R) :
    dictHomogVec y₀ (nonbasicPart P y) (basicPart P y) w ∘ (partitionColEquiv P).symm =
      homogVec y₀ y w := by
  ext (_ | idx | _)
  · simp [partitionColEquiv]
  · rcases h : P.equiv.symm idx with k | j
    · have hidx : idx = P.equiv (.inl k) := (Equiv.symm_apply_eq P.equiv).mp h
      simp [partitionColEquiv, h, ← hidx]
    · have hidx : idx = P.equiv (.inr j) := (Equiv.symm_apply_eq P.equiv).mp h
      simp [partitionColEquiv, h, ← hidx]
  · simp [partitionColEquiv]

/-- Equivalence between membership in `rowSpace (permutedHomogMatrix A₀ b c P)` and membership in
`rowSpace (homogMatrix A₀ b c)` (`main.tex:225`). -/
theorem mem_rowSpace_permutedHomogMatrix_iff [Fintype m] [DecidableEq m] [CommRing R]
    (A₀ : Matrix m n R) (b : m → R) (c : n → R) (P : BasisPartition A₀ N)
    (y₀ : R) (y : n ⊕ m → R) (w : R) :
    dictHomogVec y₀ (nonbasicPart P y) (basicPart P y) w ∈
      rowSpace (permutedHomogMatrix A₀ b c P) ↔
        homogVec y₀ y w ∈ rowSpace (homogMatrix A₀ b c) := by
  rw [permutedHomogMatrix_eq_submatrix, mem_rowSpace_submatrix_cols_iff,
    dictHomogVec_comp_partitionColEquiv_symm]

end Factorization

/-! ### Main Theorem: Primal–Dual Dictionary Bijection (`main.tex:118–125`, `main.tex:225`) -/

section MainTheorem
variable {m n N R : Type*}

/-- **Main Theorem (Homogeneous Orthogonal-Subspace Characterization)**:
For any basis partition `P` of `A = [A₀  I]`, a vector `(y, w)` with `y : n ⊕ m → R` solves the
dual dictionary `(primalDictOfPartition A₀ b c P).dual` (Equation (1.4)) if and only if
`[1, y, w] ∈ rowSpace R` (`main.tex:179–225`). -/
theorem isFullDualDictSol_dual_iff_mem_rowSpace [Fintype m] [DecidableEq m]
    [CommRing R] (A₀ : Matrix m n R) (b : m → R) (c : n → R) (P : BasisPartition A₀ N)
    (y : n ⊕ m → R) (w : R) :
    IsFullDualDictSol P (primalDictOfPartition A₀ b c P).dual y w ↔
      homogVec 1 y w ∈ rowSpace (homogMatrix A₀ b c) := by
  rw [isFullDualDictSol_iff, ← isDualDictSol_iff,
    isDualDictSol_dual_iff_mem_rowSpace_dictHomogMatrix,
    rowSpace_dictHomogMatrix_eq_permuted, mem_rowSpace_permutedHomogMatrix_iff]

/-- **Main Theorem (Primal–Dual Dictionary Bijection, `main.tex:118–125`)**:
For any basis partition `P` of `A = [A₀  I]`, `(y, w)` is a solution to the dual dictionary
`y_N = -q + Qᵀ y_B`, `w = -z* - pᵀ y_B` (Equation (1.4)) associated to the primal dictionary
`x_B = p - Q x_N`, `z = z* + qᵀ x_N` (Equation (1.3)) if and only if `(y, w)` is a solution to
the initial dual dictionary `y_dec = -c + A₀ᵀ y_slack`, `w = -bᵀ y_slack`. -/
theorem isFullDualDictSol_dual_iff_initial [Fintype m] [DecidableEq m]
    [CommRing R] (A₀ : Matrix m n R) (b : m → R) (c : n → R) (P : BasisPartition A₀ N)
    (y : n ⊕ m → R) (w : R) :
    IsFullDualDictSol P (primalDictOfPartition A₀ b c P).dual y w ↔
      IsFullDualDictSol (initialPartition A₀)
        (primalDictOfPartition A₀ b c (initialPartition A₀)).dual y w := by
  rw [isFullDualDictSol_dual_iff_mem_rowSpace, isFullDualDictSol_dual_iff_mem_rowSpace]

/-- Nonnegative specialization of the Main Theorem: for any basis partition `P`, a nonnegative
vector `y ≥ 0` together with `w` solves `(primalDictOfPartition A₀ b c P).dual` if and only if
the dual decision variables `y_slack` are dual feasible (`IsMaxDualFeasible A₀ c y_slack`),
`y_dec = -c + A₀ᵀ *ᵥ y_slack`, and `w = -b ⬝ᵥ y_slack`. -/
theorem isFullDualDictSol_dual_and_nonneg_iff_isMaxDualFeasible [Fintype m]
    [DecidableEq m] [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R]
    (A₀ : Matrix m n R) (b : m → R) (c : n → R) (P : BasisPartition A₀ N)
    (yDec : n → R) (ySlack : m → R) (w : R) :
    (IsFullDualDictSol P (primalDictOfPartition A₀ b c P).dual (Sum.elim yDec ySlack) w ∧
      ∀ k, 0 ≤ Sum.elim yDec ySlack k) ↔
      IsMaxDualFeasible A₀ c ySlack ∧ yDec = -c + A₀ᵀ *ᵥ ySlack ∧ w = -(b ⬝ᵥ ySlack) := by
  rw [isFullDualDictSol_dual_iff_mem_rowSpace, homogDualFeasible_iff_isMaxDualFeasible]

end MainTheorem

/-! ### Section 1 Example 1 (`main.tex:71–107`) -/

section Example1

/-- Constraint matrix `A₀` of Example 1 (`main.tex:74–78`):
`4x₁ + 2x₂ - 2x₃ + x₄ = 18` and `-x₁ - x₂ - 2x₃ + x₅ = -3`. -/
def example1A₀ : Matrix (Fin 2) (Fin 3) ℚ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 4
    | 0, 1 => 2
    | 0, 2 => -2
    | 1, 0 => -1
    | 1, 1 => -1
    | 1, 2 => -2
    | _, _ => 0

@[simp] lemma example1A₀_apply (i : Fin 2) (j : Fin 3) :
    example1A₀ i j =
      match i.val, j.val with
      | 0, 0 => 4
      | 0, 1 => 2
      | 0, 2 => -2
      | 1, 0 => -1
      | 1, 1 => -1
      | 1, 2 => -2
      | _, _ => 0 := by
  rw [example1A₀]; rfl

/-- Right-hand side vector `b = [18, -3]` of Example 1 (`main.tex:75–76`). -/
def example1b : Fin 2 → ℚ :=
  fun i ↦ if i.val = 0 then 18 else -3

@[simp] lemma example1b_apply (i : Fin 2) :
    example1b i = if i.val = 0 then 18 else -3 := by
  rw [example1b]

/-- Objective cost vector `c = [8, 11, -10]` of Example 1 (`main.tex:77`). -/
def example1c : Fin 3 → ℚ :=
  fun j ↦
    match j.val with
    | 0 => 8
    | 1 => 11
    | _ => -10

@[simp] lemma example1c_apply (j : Fin 3) :
    example1c j =
      match j.val with
      | 0 => 8
      | 1 => 11
      | _ => -10 := by
  rw [example1c]; rfl

/-- Verification of the initial primal dictionary of Example 1 (`main.tex:74–78`):
`x₄ = 18 - 4x₁ - 2x₂ + 2x₃`, `x₅ = -3 + x₁ + x₂ + 2x₃`, `z = 8x₁ + 11x₂ - 10x₃`. -/
theorem example1_initial_primalDict :
    let D₀ := primalDictOfPartition example1A₀ example1b example1c (initialPartition example1A₀)
    D₀.p 0 = 18 ∧ D₀.p 1 = -3 ∧
      D₀.Q 0 0 = 4 ∧ D₀.Q 0 1 = 2 ∧ D₀.Q 0 2 = -2 ∧
      D₀.Q 1 0 = -1 ∧ D₀.Q 1 1 = -1 ∧ D₀.Q 1 2 = -2 ∧
      D₀.q 0 = 8 ∧ D₀.q 1 = 11 ∧ D₀.q 2 = -10 ∧ D₀.zStar = 0 := by
  dsimp only
  rw [primalDictOfPartition_initial]
  simp

/-- Verification of the initial dual dictionary of Example 1 (`main.tex:82–87`):
`y₁ = -8 + 4y₄ - y₅`, `y₂ = -11 + 2y₄ - y₅`, `y₃ = 10 - 2y₄ - 2y₅`, `-w = -18y₄ + 3y₅`. -/
theorem example1_initial_dualDict :
    let D₀' :=
      (primalDictOfPartition example1A₀ example1b example1c (initialPartition example1A₀)).dual
    D₀'.negQ 0 = -8 ∧ D₀'.negQ 1 = -11 ∧ D₀'.negQ 2 = 10 ∧
      D₀'.QT 0 0 = 4 ∧ D₀'.QT 0 1 = -1 ∧
      D₀'.QT 1 0 = 2 ∧ D₀'.QT 1 1 = -1 ∧
      D₀'.QT 2 0 = -2 ∧ D₀'.QT 2 1 = -2 ∧
      D₀'.negZStar = 0 ∧ D₀'.negP 0 = -18 ∧ D₀'.negP 1 = 3 := by
  dsimp only
  rw [primalDictOfPartition_initial_dual]
  simp

/-- Index bijection for the single pivot of Example 1 (`main.tex:89–95`), where `x₁` enters
the basis and `x₅` leaves: basic variables `(x₄, x₁)` and nonbasic variables `(x₅, x₂, x₃)`. -/
def example1PivotEquiv : Fin 2 ⊕ Fin 3 ≃ Fin 3 ⊕ Fin 2 where
  toFun
    | .inl i => if i.val = 0 then .inr 0 else .inl 0
    | .inr j => if j.val = 0 then .inr 1 else if j.val = 1 then .inl 1 else .inl 2
  invFun
    | .inl j => if j.val = 0 then .inl 1 else if j.val = 1 then .inr 1 else .inr 2
    | .inr i => if i.val = 0 then .inl 0 else .inr 0
  left_inv x := by rcases x with i | j <;> [fin_cases i; fin_cases j] <;> rfl
  right_inv x := by rcases x with j | i <;> [fin_cases j; fin_cases i] <;> rfl

@[simp] lemma example1PivotEquiv_inl (i : Fin 2) :
    example1PivotEquiv (.inl i) = if i.val = 0 then .inr 0 else .inl 0 := by
  rw [example1PivotEquiv]; rfl

@[simp] lemma example1PivotEquiv_inr (j : Fin 3) :
    example1PivotEquiv (.inr j) =
      if j.val = 0 then .inr 1 else if j.val = 1 then .inl 1 else .inl 2 := by
  rw [example1PivotEquiv]; rfl

/-- Basis partition for the single pivot of Example 1 (`main.tex:89–95`), with invertible
basis submatrix `A_B = [[1, 4], [0, -1]]` (`det A_B = -1 ≠ 0`). -/
def example1PivotPartition : BasisPartition example1A₀ (Fin 3) where
  equiv := example1PivotEquiv
  isUnit_basis_det := by
    have hdet :
        ((slackMatrix example1A₀).submatrix id (example1PivotEquiv ∘ Sum.inl)).det = -1 := by
      rw [Matrix.det_fin_two]
      simp [Function.comp_apply]
    rw [hdet]
    norm_num

@[simp] lemma example1PivotPartition_equiv :
    example1PivotPartition.equiv = example1PivotEquiv := by
  rw [example1PivotPartition]

private lemma example1_basisMatrix_inv :
    (basisMatrix example1PivotPartition)⁻¹ =
      Matrix.of fun i k : Fin 2 ↦
        match i.val, k.val with
        | 0, 0 => 1
        | 0, 1 => 4
        | 1, 0 => 0
        | 1, 1 => -1
        | _, _ => 0 := by
  apply Matrix.inv_eq_left_inv
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private lemma example1_basisMatrix_inv_transpose :
    ((basisMatrix example1PivotPartition)⁻¹)ᵀ =
      Matrix.of fun i k : Fin 2 ↦
        match i.val, k.val with
        | 0, 0 => 1
        | 0, 1 => 0
        | 1, 0 => 4
        | 1, 1 => -1
        | _, _ => 0 := by
  rw [example1_basisMatrix_inv]
  ext i k
  rw [Matrix.transpose_apply]
  fin_cases i <;> fin_cases k <;> simp

/-- Verification of the pivoted primal dictionary of Example 1 (`main.tex:91–95`):
`x₄ = 6 - 4x₅ + 2x₂ + 10x₃`, `x₁ = 3 + x₅ - x₂ - 2x₃`, `z = 24 + 8x₅ + 3x₂ - 26x₃`. -/
theorem example1_pivot_primalDict :
    let D₁ := primalDictOfPartition example1A₀ example1b example1c example1PivotPartition
    D₁.p 0 = 6 ∧ D₁.p 1 = 3 ∧
      D₁.Q 0 0 = 4 ∧ D₁.Q 0 1 = -2 ∧ D₁.Q 0 2 = -10 ∧
      D₁.Q 1 0 = -1 ∧ D₁.Q 1 1 = 1 ∧ D₁.Q 1 2 = 2 ∧
      D₁.q 0 = 8 ∧ D₁.q 1 = 3 ∧ D₁.q 2 = -26 ∧ D₁.zStar = 24 := by
  dsimp only
  simp only [primalDictOfPartition_p, primalDictOfPartition_Q, primalDictOfPartition_q,
    primalDictOfPartition_zStar]
  rw [example1_basisMatrix_inv_transpose, example1_basisMatrix_inv]
  simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two, Matrix.one_apply]
  norm_num

/-- Verification of the pivoted dual dictionary of Example 1 (`main.tex:99–103`):
`y₅ = -8 + 4y₄ - y₁`, `y₂ = -3 - 2y₄ + y₁`, `y₃ = 26 - 10y₄ + 2y₁`, `-w = -24 - 6y₄ - 3y₁`. -/
theorem example1_pivot_dualDict :
    let D₁' := (primalDictOfPartition example1A₀ example1b example1c example1PivotPartition).dual
    D₁'.negQ 0 = -8 ∧ D₁'.negQ 1 = -3 ∧ D₁'.negQ 2 = 26 ∧
      D₁'.QT 0 0 = 4 ∧ D₁'.QT 0 1 = -1 ∧
      D₁'.QT 1 0 = -2 ∧ D₁'.QT 1 1 = 1 ∧
      D₁'.QT 2 0 = -10 ∧ D₁'.QT 2 1 = 2 ∧
      D₁'.negZStar = -24 ∧ D₁'.negP 0 = -6 ∧ D₁'.negP 1 = -3 := by
  have hp := example1_pivot_primalDict
  dsimp only at hp ⊢
  rcases hp with ⟨hp0, hp1, hQ00, hQ01, hQ02, hQ10, hQ11, hQ12, hq0, hq1, hq2, hz⟩
  simp only [PrimalDictionary.dual_negQ, PrimalDictionary.dual_QT, PrimalDictionary.dual_negZStar,
    PrimalDictionary.dual_negP, Pi.neg_apply, Matrix.transpose_apply]
  refine ⟨?_, ?_, ?_, hQ00, hQ10, hQ01, hQ11, hQ02, hQ12, ?_, ?_, ?_⟩
  · simp only [hq0]
  · simp only [hq1]
  · simp only [hq2]
    norm_num
  · simp only [hz]
  · simp only [hp0]
  · simp only [hp1]

end Example1

end Papers.arxiv_2310_02268
