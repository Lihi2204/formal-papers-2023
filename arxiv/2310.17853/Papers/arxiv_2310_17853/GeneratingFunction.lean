module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Rahman polynomials",
   arXiv:2310.17853 (arXiv:2310.17853v1), https://arxiv.org/abs/2310.17853, DOI:
   https://doi.org/10.1007/s11139-024-00966-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2310_17853.PolynomialDefs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rahman Polynomials: Generating Function, Duality, and Orthogonality

Mizukawa's generating function, hypergeometric duality and column-permutation symmetry, degree-one
evaluation and parameter recovery, multinomial moments, orthogonality, squared norms, and basis
completeness for Ryu Sasaki, *Rahman polynomials*, `arXiv:2310.17853v1`, formalized under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2310_17853.ascPochhammer_eval_neg_nat_eq_zero_of_lt`,
  `ascPochhammer_eval_neg_nat_of_le`, `ascPochhammer_eval_neg_nat_ne_zero`,
  `rahmanHypergeom_zero_left`, `rahmanHypergeom_zero_right`, `rahmanHypergeom_duality`,
  `rahmanHypergeom_perm_col`: terminating Aomoto--Gelfand hypergeometric identities and duality.
- `Papers.arxiv_2310_17853.unitMultiIndex`, `rahmanHypergeom_unitMultiIndex`,
  `sysParam_eq_of_rahmanPolyVec_unitMultiIndex`, `rahmanMvPoly_eq_of_rahmanPolyVec_unitMultiIndex`:
  degree-one evaluation and unique recovery of $\bm{u}$.
- `Papers.arxiv_2310_17853.rahmanGenFun_eq_sum`, `IsDegreeOneOrthogonal`,
  `rahmanPolyVec_orthogonal`, `degreeOne_orthogonality_iff`, `rahmanPolyVec_norm_sq`,
  `rahmanPolyVec_norm_sq_pos`, `linearIndependent_rahmanPolyVec`, `rahmanPolyBasis`: Mizukawa's
  generating-function expansion, full orthogonality, squared norms, and basis completeness.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.17853v1`):

- `\label{Pm}`, `\label{aurel}` (`main.tex:479-514`):
  `rahmanHypergeom_zero_left`, `rahmanHypergeom_zero_right`, `rahmanGenFun_eq_sum`.
- `\label{pmort}` (`main.tex:486-489`): `IsDegreeOneOrthogonal`, `rahmanPolyVec_orthogonal`,
  `degreeOne_orthogonality_iff`, `rahmanPolyVec_norm_sq`, `rahmanPolyVec_norm_sq_pos`,
  `linearIndependent_rahmanPolyVec`, `rahmanPolyBasis`.
- `\label{deg1enough}` (`main.tex:545-549`): `rahmanHypergeom_unitMultiIndex`,
  `sysParam_apply_eq_of_rahmanPolyVec_unitMultiIndex`,
  `sysParam_eq_of_rahmanPolyVec_unitMultiIndex`, `rahmanMvPoly_eq_of_rahmanPolyVec_unitMultiIndex`.
- `\label{em1}` duality (`main.tex:831-836`): `rahmanHypergeom_duality`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2310_17853
open Finset Matrix Polynomial

private theorem fac_ne_zero (k : ℕ) : (k.factorial : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
/-- Rising Pochhammer polynomial $(-m)_k$ vanishes whenever $m < k$. -/
theorem ascPochhammer_eval_neg_nat_eq_zero_of_lt {m k : ℕ} (h : m < k) :
    (ascPochhammer ℝ k).eval (-(m : ℝ)) = 0 := (ascPochhammer_eval_eq_prod _ _).trans <|
  Finset.prod_eq_zero (Finset.mem_range.mpr h) (neg_add_cancel (m : ℝ))
/-- Explicit factorial ratio $(-m)_k = (-1)^k \frac{m!}{(m - k)!}$ when $k \le m$. -/
theorem ascPochhammer_eval_neg_nat_of_le {k m : ℕ} (h : k ≤ m) :
    (ascPochhammer ℝ k).eval (-(m : ℝ)) =
      (-1 : ℝ) ^ k * ((m.factorial : ℝ) / ((m - k).factorial : ℝ)) := by
  have hmul : ((m - k).factorial : ℝ) * (ascPochhammer ℝ k).eval (-(m : ℝ)) =
      (-1 : ℝ) ^ k * (m.factorial : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : k ≤ m := Nat.le_of_succ_le h; have hsub : m - k = (m - (k + 1)) + 1 := by omega
      have hfac : ((m - k).factorial : ℝ) = ((m - k : ℕ) : ℝ) * ((m - (k + 1)).factorial : ℝ) :=
        by exact_mod_cast (by rw [hsub, Nat.factorial_succ, ← hsub] :
          (m - k).factorial = (m - k) * (m - (k + 1)).factorial)
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast, show -(m : ℝ) + (k : ℝ) = -((m - k : ℕ) : ℝ) by
          rw [Nat.cast_sub hk]; ring, pow_succ]
      linear_combination (ascPochhammer ℝ k).eval (-(m : ℝ)) * hfac - ih hk
  field_simp [fac_ne_zero (m - k)]; linarith
/-- For $k \le N$, the rising Pochhammer value $(-N)_k$ is nonzero. -/
theorem ascPochhammer_eval_neg_nat_ne_zero {k N : ℕ} (h : k ≤ N) :
    (ascPochhammer ℝ k).eval (-(N : ℝ)) ≠ 0 := by
  rw [ascPochhammer_eval_neg_nat_of_le h]
  exact mul_ne_zero (pow_ne_zero k (by norm_num)) (div_ne_zero (fac_ne_zero _) (fac_ne_zero _))
private theorem exists_entry_pos_of_ne_zero {n : ℕ} {c : Matrix (Fin n) (Fin n) ℕ} (hc : c ≠ 0) :
    ∃ i j, 0 < c i j := by
  by_contra! h; exact hc (Matrix.ext fun i j ↦ Nat.eq_zero_of_le_zero (h i j))
/-- Evaluating $P_{\bm{0}}(\bm{x}; \bm{u})$ at the zero multi-index yields $1$. -/
@[simp] theorem rahmanHypergeom_zero_left {n : ℕ} (N : ℕ) (u : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : rahmanHypergeom N u 0 x = 1 := by
  rw [rahmanHypergeom_def, Finset.sum_eq_single 0 (fun c _ hc ↦ ?_) (by simp)]; · simp
  obtain ⟨i, j, hij⟩ := exists_entry_pos_of_ne_zero hc
  have hp := hij.trans_le (Finset.single_le_sum (f := fun i' ↦ c i' j) (fun _ _ ↦ Nat.zero_le _)
    (mem_univ i))
  have hz : (∏ j', (ascPochhammer ℝ (∑ i', c i' j')).eval (-((0 : Fin n → ℕ) j' : ℝ))) = 0 :=
    Finset.prod_eq_zero (mem_univ j) (by simpa using ascPochhammer_eval_neg_nat_eq_zero_of_lt hp)
  rw [hz]; simp
/-- Evaluating $P_{\bm{m}}(\bm{0}; \bm{u})$ at the origin yields $1$. -/
@[simp] theorem rahmanHypergeom_zero_right {n : ℕ} (N : ℕ) (u : Matrix (Fin n) (Fin n) ℝ)
    (m : Fin n → ℕ) : rahmanHypergeom N u m 0 = 1 := by
  rw [rahmanHypergeom_def, Finset.sum_eq_single 0 (fun c _ hc ↦ ?_) (by simp)]; · simp
  obtain ⟨i, j, hij⟩ := exists_entry_pos_of_ne_zero hc
  have hp := hij.trans_le (Finset.single_le_sum (f := fun j' ↦ c i j') (fun _ _ ↦ Nat.zero_le _)
    (mem_univ j))
  have hz : (∏ i', (ascPochhammer ℝ (∑ j', c i' j')).eval (-(0 : Fin n → ℝ) i')) = 0 :=
    Finset.prod_eq_zero (mem_univ i) (by simpa using ascPochhammer_eval_neg_nat_eq_zero_of_lt hp)
  rw [hz]; simp
/-- Variable-degree duality $P_{\bm{m}}(\bm{x}; \bm{u}) = P_{\bm{x}}(\bm{m}; \bm{u}^T)$. -/
theorem rahmanHypergeom_duality {n : ℕ} (N : ℕ) (u : Matrix (Fin n) (Fin n) ℝ) (x m : Fin n → ℕ) :
    rahmanHypergeom N u m (fun i ↦ (x i : ℝ)) = rahmanHypergeom N uᵀ x (fun j ↦ (m j : ℝ)) := by
  rw [rahmanHypergeom_def, rahmanHypergeom_def]
  refine Finset.sum_nbij Matrix.transpose (fun c hc ↦ ?_) (fun _ _ _ _ h ↦
    Matrix.transpose_injective h) (fun c hc ↦ ⟨cᵀ, ?_, c.transpose_transpose⟩) fun c _ ↦ ?_
  · rw [mem_natMatrixSimplex] at hc ⊢; simpa [Matrix.transpose_apply, Finset.sum_comm] using hc
  · rw [Finset.mem_coe, mem_natMatrixSimplex] at hc ⊢
    simpa [Matrix.transpose_apply, Finset.sum_comm] using hc
  · simp only [Matrix.transpose_apply]; rw [Finset.sum_comm (f := fun i j ↦ c j i),
      Finset.prod_comm (f := fun i j ↦ u j i ^ c j i),
      Finset.prod_comm (f := fun i j ↦ ((c j i).factorial : ℝ)),
      mul_comm (∏ i, (ascPochhammer ℝ (∑ j, c i j)).eval (-(x i : ℝ)))]
/-- Symmetric-group invariance of $P_{\bm{m}}(\bm{x}; \bm{u})$ under column permutation. -/
theorem rahmanHypergeom_perm_col {n : ℕ} (N : ℕ) (u : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (m : Fin n → ℕ) (x : Fin n → ℝ) :
    rahmanHypergeom N (Matrix.of fun i j ↦ u i (σ j)) (m ∘ σ) x = rahmanHypergeom N u m x := by
  rw [rahmanHypergeom_def, rahmanHypergeom_def]
  refine (Finset.sum_nbij (fun c : Matrix (Fin n) (Fin n) ℕ ↦ Matrix.of fun i j ↦ c i (σ j))
    (fun c hc ↦ ?_) (fun _ _ _ _ h ↦ Matrix.ext fun i j ↦ by
      simpa using congr_arg (fun M : Matrix (Fin n) (Fin n) ℕ ↦ M i (σ.symm j)) h)
    (fun c hc ↦ ⟨Matrix.of fun i j ↦ c i (σ.symm j), ?_, by ext; simp⟩) fun c _ ↦ ?_).symm
  · rw [mem_natMatrixSimplex] at hc ⊢; simpa [fun i ↦ Equiv.sum_comp σ (fun j ↦ c i j)] using hc
  · rw [Finset.mem_coe, mem_natMatrixSimplex] at hc ⊢
    simpa [fun i ↦ Equiv.sum_comp σ.symm (fun j ↦ c i j)] using hc
  · have hr (i : Fin n) : (∑ j, c i (σ j)) = ∑ j, c i j := Equiv.sum_comp σ (fun j ↦ c i j)
    have hc := Equiv.prod_comp σ (fun j ↦ (ascPochhammer ℝ (∑ i, c i j)).eval (-(m j : ℝ)))
    have hu : (∏ i, ∏ j, u i (σ j) ^ c i (σ j)) = ∏ i, ∏ j, u i j ^ c i j :=
      Finset.prod_congr rfl fun i _ ↦ Equiv.prod_comp σ (fun j ↦ u i j ^ c i j)
    have hf : (∏ i, ∏ j, ((c i (σ j)).factorial : ℝ)) = ∏ i, ∏ j, ((c i j).factorial : ℝ) :=
      Finset.prod_congr rfl fun i _ ↦ Equiv.prod_comp σ (fun j ↦ ((c i j).factorial : ℝ))
    simp only [Matrix.of_apply, Function.comp_apply, hr, hc, hu, hf]
/-- The $j$-th standard unit multi-index $\bm{e}_j \in \mathbb{N}_0^n$. -/
def unitMultiIndex {n : ℕ} (j : Fin n) : Fin n → ℕ := Pi.single j 1
/-- Unapplied definitional unfolding of `unitMultiIndex`. -/
theorem unitMultiIndex_def {n : ℕ} (j : Fin n) : unitMultiIndex j = Pi.single j 1 := (rfl)
@[simp, grind =] theorem unitMultiIndex_apply {n : ℕ} (j i : Fin n) :
    unitMultiIndex j i = if i = j then 1 else 0 := by simp [unitMultiIndex_def, Pi.single_apply]
/-- Coordinate sum of any standard unit multi-index equals $1$. -/
theorem sum_unitMultiIndex {n : ℕ} (j : Fin n) : ∑ i, unitMultiIndex j i = 1 := by
  simp [unitMultiIndex_apply]
/-- Every unit multi-index belongs to `simplexLattice n N` when $1 \le N$. -/
theorem unitMultiIndex_mem_simplexLattice {n N : ℕ} (hN : 1 ≤ N) (j : Fin n) :
    unitMultiIndex j ∈ simplexLattice n N := by
  rw [mem_simplexLattice, sum_unitMultiIndex]; exact hN
private def singleMat {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i' j' ↦ (if i' = i then 1 else 0) * (if j' = j then 1 else 0)
/-- Degree-one evaluation $P_{\bm{e}_j}(\bm{x}; \bm{u}) = 1 - N^{-1} \sum_i u_{ij} x_i$. -/
theorem rahmanHypergeom_unitMultiIndex {n N : ℕ} (hN : 1 ≤ N) (u : Matrix (Fin n) (Fin n) ℝ)
    (j : Fin n) (x : Fin n → ℝ) :
    rahmanHypergeom N u (unitMultiIndex j) x = 1 - (N : ℝ)⁻¹ * ∑ i, u i j * x i := by
  rw [rahmanHypergeom_def]; let S := insert 0 (univ.image fun i : Fin n ↦ singleMat i j)
  have hr (i i' : Fin n) : (∑ k, singleMat i j i' k) = if i' = i then 1 else 0 := by
    simp [singleMat]
  have hc (i k : Fin n) : (∑ i', singleMat i j i' k) = if k = j then 1 else 0 := by
    simp [singleMat]
  have hsub : S ⊆ natMatrixSimplex n N := fun c hcS ↦ by
    rcases Finset.mem_insert.mp hcS with rfl | hc'; · simp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc'; rw [mem_natMatrixSimplex]; simpa [hr] using hN
  rw [← Finset.sum_subset hsub]
  · have h0not : (0 : Matrix (Fin n) (Fin n) ℕ) ∉ univ.image (singleMat · j) := fun hx ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      simpa [singleMat] using congr_arg (fun M : Matrix (Fin n) (Fin n) ℕ ↦ M i j) hi
    have hinj : Function.Injective (fun i : Fin n ↦ singleMat i j) := fun i₁ i₂ h ↦ by
      by_contra hne; simpa [singleMat, hne] using congr_arg (fun M ↦ M i₁ j) h
    rw [Finset.sum_insert h0not, Finset.sum_image (fun _ _ _ _ h ↦ hinj h),
      show (1 : ℝ) - (N : ℝ)⁻¹ * ∑ i, u i j * x i = 1 + ∑ i, -(N : ℝ)⁻¹ * (u i j * x i) by
        simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring]
    simp only [Finset.sum_const_zero, ascPochhammer_zero, Polynomial.eval_one,
      Finset.prod_const_one, Matrix.zero_apply, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, div_one]; refine congrArg (1 + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hp1 : (∏ i', (ascPochhammer ℝ (∑ k, singleMat i j i' k)).eval (-x i')) = -x i := by
      rw [Finset.prod_eq_single i] <;> simp +contextual [hr]
    have hp2 : (∏ k, (ascPochhammer ℝ (∑ i', singleMat i j i' k)).eval
        (-(unitMultiIndex j k : ℝ))) = -1 := by
      rw [Finset.prod_eq_single j] <;> simp +contextual [hc]
    have hu' : (∏ i', ∏ k, u i' k ^ singleMat i j i' k) = u i j := by
      rw [Finset.prod_eq_single i (fun i' _ hi' ↦ Finset.prod_eq_one fun _ _ ↦ by
        simp [singleMat, hi']) (by simp), Finset.prod_eq_single j] <;> simp +contextual [singleMat]
    have hf' : (∏ i', ∏ k, ((singleMat i j i' k).factorial : ℝ)) = 1 :=
      Finset.prod_eq_one fun _ _ ↦ Finset.prod_eq_one fun _ _ ↦ by
        simp only [singleMat, Matrix.of_apply]; split_ifs <;> simp
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hp1, hp2, show (∑ i', ∑ k, singleMat i j i' k) = 1 by simp [hr], hu', hf']
    simp only [ascPochhammer_one, Polynomial.eval_X, div_one]; field_simp [hN0]
  · intro c _ hcS
    suffices (∏ k, (ascPochhammer ℝ (∑ i, c i k)).eval (-(unitMultiIndex j k : ℝ))) = 0 by
      rw [this]; simp
    by_contra hnz; apply hcS; have hle (k : Fin n) : ∑ i, c i k ≤ unitMultiIndex j k := by
      by_contra! hgt
      exact hnz (Finset.prod_eq_zero (mem_univ k) (ascPochhammer_eval_neg_nat_eq_zero_of_lt hgt))
    have h0 (i k : Fin n) (hkj : k ≠ j) : c i k = 0 := by
      have := (Finset.single_le_sum (f := fun a ↦ c a k) (fun _ _ ↦ Nat.zero_le _)
        (mem_univ i)).trans (hle k)
      simp only [unitMultiIndex_apply, hkj, ite_false] at this; exact Nat.eq_zero_of_le_zero this
    have hcj := hle j; simp only [unitMultiIndex_apply, ite_true] at hcj
    interval_cases hs : ∑ i, c i j
    · refine Finset.mem_insert.mpr (Or.inl (Matrix.ext fun i k ↦ ?_))
      by_cases hkj : k = j; · subst hkj; exact Finset.sum_eq_zero_iff.mp hs i (mem_univ i)
      exact h0 i k hkj
    · obtain ⟨i, _, hi0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i, c i j ≠ 0)
      have hi1 : c i j = 1 := by
        have := Finset.single_le_sum (f := fun a ↦ c a j) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
        omega
      have hi' (i' : Fin n) (h : i' ≠ i) : c i' j = 0 := by
        have := Finset.add_le_sum (f := fun a ↦ c a j) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
          (mem_univ i') (Ne.symm h); omega
      refine Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i, mem_univ i,
        Matrix.ext fun i' k ↦ ?_⟩))
      by_cases hkj : k = j; · subst hkj; by_cases h : i' = i <;> simp [singleMat, h, hi1, hi']
      simp [singleMat, hkj, h0 i' k hkj]
/-- Degree-one evaluation on `simplexLattice n N`. -/
theorem rahmanPolyVec_unitMultiIndex_apply {n N : ℕ} (hN : 1 ≤ N) (u : Matrix (Fin n) (Fin n) ℝ)
    (j : Fin n) (x : simplexLattice n N) :
    rahmanPolyVec N u (unitMultiIndex j) x = 1 - (N : ℝ)⁻¹ * ∑ i, u i j * (x.1 i : ℝ) := by
  rw [rahmanPolyVec_apply, rahmanHypergeom_unitMultiIndex hN]
/-- Explicit recovery of each entry $u_{ij}$ from $P_{\bm{e}_j}(\bm{e}_i; \bm{u})$. -/
theorem sysParam_apply_eq_of_rahmanPolyVec_unitMultiIndex {n N : ℕ} (hN : 1 ≤ N)
    (u : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : u i j = (N : ℝ) * (1 - rahmanPolyVec N u
      (unitMultiIndex j) ⟨unitMultiIndex i, unitMultiIndex_mem_simplexLattice hN i⟩) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hev : (∑ i' : Fin n, u i' j * (unitMultiIndex i i' : ℝ)) = u i j := by
    simp [unitMultiIndex_apply]
  rw [rahmanPolyVec_unitMultiIndex_apply hN, hev]; field_simp [hN0]; ring
/-- The $n$ degree-one polynomials on $\mathcal{X}$ uniquely determine $\bm{u}$ when $1 \le N$. -/
theorem sysParam_eq_of_rahmanPolyVec_unitMultiIndex {n N : ℕ} (hN : 1 ≤ N)
    {u₁ u₂ : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ j, rahmanPolyVec N u₁ (unitMultiIndex j) = rahmanPolyVec N u₂ (unitMultiIndex j)) :
    u₁ = u₂ := by ext i j; rw [sysParam_apply_eq_of_rahmanPolyVec_unitMultiIndex hN u₁ i j,
      sysParam_apply_eq_of_rahmanPolyVec_unitMultiIndex hN u₂ i j, h j]
/-- Agreement of degree-one polynomials on $\mathcal{X}$ implies equality of all $P_{\bm{m}}$. -/
theorem rahmanMvPoly_eq_of_rahmanPolyVec_unitMultiIndex {n N : ℕ} (hN : 1 ≤ N)
    {u₁ u₂ : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ j, rahmanPolyVec N u₁ (unitMultiIndex j) = rahmanPolyVec N u₂ (unitMultiIndex j))
    (m : Fin n → ℕ) : rahmanMvPoly N u₁ m = rahmanMvPoly N u₂ m := by
  rw [sysParam_eq_of_rahmanPolyVec_unitMultiIndex hN h]
/-- Multinomial expansion of $(c_0 + \sum_{j=1}^n w_j)^M$ over `simplexLattice n M`. -/
theorem add_sum_pow_eq_sum_simplexLattice {n : ℕ} (M : ℕ) (c₀ : ℝ) (w : Fin n → ℝ) :
    (c₀ + ∑ j, w j) ^ M = ∑ d ∈ simplexLattice n M,
      (simplexChoose M d : ℝ) * c₀ ^ (M - ∑ j, d j) * ∏ j, w j ^ d j := by
  let v : Fin (n + 1) → ℝ := Fin.cons c₀ w
  rw [show c₀ + ∑ j, w j = ∑ k : Fin (n + 1), v k by rw [Fin.sum_univ_succ]; rfl,
    Finset.sum_pow_eq_sum_piAntidiag, ← Finset.sum_attach (s := Finset.piAntidiag univ M),
    ← Finset.sum_attach (s := simplexLattice n M)]
  refine (Equiv.sum_comp (simplexLatticeEquivPiAntidiag n M) _).symm.trans
    (Finset.sum_congr rfl fun d _ ↦ ?_)
  simp only [simplexLatticeEquivPiAntidiag_apply, Fin.prod_univ_succ, extendSimplex_zero,
    extendSimplex_succ, v, Fin.cons_zero, Fin.cons_succ,
    simplexChoose_of_le (mem_simplexLattice.mp d.2)]; ring
private theorem sum_tsub_eq_tsub_sum {ι : Type*} (s : Finset ι) {f g : ι → ℕ}
    (h : ∀ i ∈ s, g i ≤ f i) : (∑ i ∈ s, (f i - g i)) = (∑ i ∈ s, f i) - ∑ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Finset.sum_cons,
      ih (fun i hi ↦ h i (Finset.mem_cons_of_mem hi))]; have := h a (Finset.mem_cons_self a s)
    have := Finset.sum_le_sum fun i hi ↦ h i (Finset.mem_cons_of_mem hi); omega
private theorem sum_simplexLattice_of_le_eq {n N : ℕ} {s : Fin n → ℕ} (hs : ∑ j, s j ≤ N)
    (g : (Fin n → ℕ) → ℝ) (hz : ∀ m ∈ simplexLattice n N, (¬ ∀ j, s j ≤ m j) → g m = 0) :
    ∑ m ∈ simplexLattice n N, g m = ∑ d ∈ simplexLattice n (N - ∑ j, s j), g (s + d) := by
  have hsub : (simplexLattice n (N - ∑ j, s j)).image (s + ·) ⊆ simplexLattice n N :=
    fun m hm ↦ by obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm; have := mem_simplexLattice.mp hd
                  rw [mem_simplexLattice]; simp only [Pi.add_apply, Finset.sum_add_distrib]; omega
  have hinj : Function.Injective (fun d : Fin n → ℕ ↦ s + d) := fun _ _ h ↦ by
    ext j; have := congr_fun h j; simp only [Pi.add_apply] at this; omega
  rw [← Finset.sum_subset hsub (fun m hm hm_not ↦ hz m hm fun hall ↦ hm_not
    (Finset.mem_image.mpr ⟨m - s, mem_simplexLattice.mpr (by
      have := mem_simplexLattice.mp hm
      have := sum_tsub_eq_tsub_sum univ (f := m) (g := s) (fun j _ ↦ hall j)
      simp only [Pi.sub_apply]; omega), funext fun j ↦ Nat.add_sub_of_le (hall j)⟩)),
    Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
private theorem genLinearFactor_pow_eq_sum {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (m : ℕ) (t : Fin n → ℝ) : genLinearFactor u i t ^ m = ∑ r ∈ simplexLattice n m,
      ((ascPochhammer ℝ (∑ j, r j)).eval (-(m : ℝ)) * ((∏ j, u i j ^ r j) /
        ∏ j, ((r j).factorial : ℝ))) * (1 + ∑ j, t j) ^ (m - ∑ j, r j) * ∏ j, t j ^ r j := by
  have hsplit : 1 + ∑ j, (1 - u i j) * t j = (1 + ∑ j, t j) + ∑ j, (-u i j * t j) := by
    have : (∑ j, (1 - u i j) * t j) = (∑ j, t j) + ∑ j, (-u i j * t j) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  rw [genLinearFactor_def, hsplit, add_sum_pow_eq_sum_simplexLattice]
  refine Finset.sum_congr rfl fun r hr ↦ ?_; have hr_le : ∑ j, r j ≤ m := mem_simplexLattice.mp hr
  have hfac : (simplexChoose m r : ℝ) * (((m - ∑ j, r j).factorial : ℝ) *
      ∏ j, ((r j).factorial : ℝ)) = (m.factorial : ℝ) := by
    exact_mod_cast simplexChoose_mul_factorial hr_le
  have hch : (simplexChoose m r : ℝ) * (-1 : ℝ) ^ (∑ j, r j) =
      (ascPochhammer ℝ (∑ j, r j)).eval (-(m : ℝ)) / (∏ j, ((r j).factorial : ℝ)) := by
    rw [ascPochhammer_eval_neg_nat_of_le hr_le,
      eq_div_iff (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ fac_ne_zero _), ← hfac]
    field_simp [fac_ne_zero _]
  simp_rw [show ∀ j, (-u i j * t j) ^ r j = (-1 : ℝ) ^ r j * (u i j ^ r j * t j ^ r j) from
    fun j ↦ by rw [show -u i j * t j = -1 * (u i j * t j) by ring, mul_pow, mul_pow],
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  linear_combination ((∏ j, u i j ^ r j) * (1 + ∑ j, t j) ^ (m - ∑ j, r j) * ∏ j, t j ^ r j) * hch
private theorem inner_simplexChoose_pochhammer_sum {n N : ℕ} {s : Fin n → ℕ} (hs : ∑ j, s j ≤ N)
    (t : Fin n → ℝ) : (1 + ∑ j, t j) ^ (N - ∑ j, s j) * (∏ j, t j ^ s j) =
      ∑ m ∈ simplexLattice n N, (simplexChoose N m : ℝ) *
        ((∏ j, (ascPochhammer ℝ (s j)).eval (-(m j : ℝ))) /
          (ascPochhammer ℝ (∑ j, s j)).eval (-(N : ℝ))) * ∏ j, t j ^ m j := by
  let R := N - ∑ j, s j; have hR : (1 + ∑ j, t j) ^ R =
      ∑ d ∈ simplexLattice n R, (simplexChoose R d : ℝ) * ∏ j, t j ^ d j := by
    simpa using add_sum_pow_eq_sum_simplexLattice R 1 t
  rw [sum_simplexLattice_of_le_eq hs _ (fun m _ hnot ↦ by
      push Not at hnot; obtain ⟨j, hj⟩ := hnot
      rw [Finset.prod_eq_zero (mem_univ j) (ascPochhammer_eval_neg_nat_eq_zero_of_lt hj)]; simp),
    hR, Finset.sum_mul]; refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_le : ∑ j, d j ≤ R := mem_simplexLattice.mp hd
  have hm_le : ∑ j, (s + d) j ≤ N := by simp only [Pi.add_apply, Finset.sum_add_distrib]; omega
  have hpoch : (∏ j, (ascPochhammer ℝ (s j)).eval (-((s + d) j : ℝ))) = (-1 : ℝ) ^ (∑ j, s j) *
      ((∏ j, (((s + d) j).factorial : ℝ)) / ∏ j, ((d j).factorial : ℝ)) := by
    simp_rw [show ∀ j, (ascPochhammer ℝ (s j)).eval (-((s + d) j : ℝ)) =
        (-1 : ℝ) ^ (s j) * ((((s + d) j).factorial : ℝ) / ((d j).factorial : ℝ)) from fun j ↦ by
      simp only [Pi.add_apply]
      rw [ascPochhammer_eval_neg_nat_of_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left],
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_div_distrib]
  have hrem : N - ∑ j, (s + d) j = R - ∑ j, d j := by
    simp only [R, Pi.add_apply, Finset.sum_add_distrib]; omega
  have hsm : (simplexChoose N (s + d) : ℝ) * (((R - ∑ j, d j).factorial : ℝ) *
      ∏ j, (((s + d) j).factorial : ℝ)) = (N.factorial : ℝ) := by
    have := simplexChoose_mul_factorial hm_le; rw [hrem] at this; exact_mod_cast this
  have hsd : (simplexChoose R d : ℝ) * (((R - ∑ j, d j).factorial : ℝ) *
      ∏ j, ((d j).factorial : ℝ)) = (R.factorial : ℝ) := by
    exact_mod_cast simplexChoose_mul_factorial hd_le
  rw [mul_assoc, show (∏ j, t j ^ d j) * (∏ j, t j ^ s j) = ∏ j, t j ^ ((s + d) j) by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp [Pi.add_apply, pow_add, mul_comm]]
  congr 1; rw [hpoch, ascPochhammer_eval_neg_nat_of_le hs]
  field_simp [pow_ne_zero (∑ j, s j) (by norm_num : (-1 : ℝ) ≠ 0), fac_ne_zero N, fac_ne_zero R,
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ fac_ne_zero _]
  exact mul_left_cancel₀ (fac_ne_zero (R - ∑ j, d j)) (by
    dsimp only [R] at hsd ⊢; linear_combination (N.factorial : ℝ) * hsd - (R.factorial : ℝ) * hsm)
/-- Mizukawa's generating-function identity on $\mathcal{X}$. -/
theorem rahmanGenFun_eq_sum {n N : ℕ} (u : Matrix (Fin n) (Fin n) ℝ) {x : Fin n → ℕ}
    (hx : ∑ i, x i ≤ N) (t : Fin n → ℝ) : rahmanGenFun N u x t = ∑ m ∈ simplexLattice n N,
      (simplexChoose N m : ℝ) * rahmanHypergeom N u m (fun i ↦ (x i : ℝ)) * ∏ j, t j ^ m j := by
  let S := 1 + ∑ j, t j; have hmat : rahmanGenFun N u x t = ∑ c ∈ natMatrixSimplex n N,
      ((∏ i, (ascPochhammer ℝ (∑ j, c i j)).eval (-(x i : ℝ))) *
        ((∏ i, ∏ j, u i j ^ c i j) / (∏ i, ∏ j, ((c i j).factorial : ℝ)))) *
        S ^ (N - ∑ i, ∑ j, c i j) * ∏ j, t j ^ (∑ i, c i j) := by
    rw [rahmanGenFun_eq_mul_prod]
    let F (i : Fin n) (r : Fin n → ℕ) : ℝ := ((ascPochhammer ℝ (∑ j, r j)).eval (-(x i : ℝ)) *
      ((∏ j, u i j ^ r j) / (∏ j, ((r j).factorial : ℝ)))) * S ^ (x i - ∑ j, r j) * ∏ j, t j ^ r j
    have hfac (i : Fin n) :
        genLinearFactor u i t ^ x i = ∑ r : simplexLattice n (x i), F i r.1 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach (simplexLattice n (x i)) (F i)]
      exact genLinearFactor_pow_eq_sum u i (x i) t
    simp_rw [hfac, Fintype.prod_sum, Finset.mul_sum]
    let emb : ((i : Fin n) → simplexLattice n (x i)) ↪ Matrix (Fin n) (Fin n) ℕ :=
      ⟨fun f ↦ Matrix.of fun i j ↦ (f i).1 j, fun _ _ h ↦ by
        ext i j; exact congr_arg (fun M : Matrix (Fin n) (Fin n) ℕ ↦ M i j) h⟩
    have hsub : univ.map emb ⊆ natMatrixSimplex n N := fun c hc ↦ by
      obtain ⟨f, _, rfl⟩ := Finset.mem_map.mp hc; exact mem_natMatrixSimplex.mpr
        ((Finset.sum_le_sum fun i _ ↦ mem_simplexLattice.mp (f i).2).trans hx)
    rw [← Finset.sum_subset hsub, Finset.sum_map]
    · refine Finset.sum_congr rfl fun f _ ↦ ?_
      have hf (i : Fin n) : ∑ j, (f i).1 j ≤ x i := mem_simplexLattice.mp (f i).2
      have hpow_S : S ^ (N - ∑ i, x i) * ∏ i, S ^ (x i - ∑ j, (f i).1 j) =
          S ^ (N - ∑ i, ∑ j, (f i).1 j) := by
        rw [Finset.prod_pow_eq_pow_sum, ← pow_add]; congr 1
        have := sum_tsub_eq_tsub_sum univ (f := x) (g := fun i ↦ ∑ j, (f i).1 j) (fun i _ ↦ hf i)
        have := Finset.sum_le_sum fun i (_ : i ∈ univ) ↦ hf i; omega
      have hpow_t : (∏ i, ∏ j, t j ^ (f i).1 j) = ∏ j, t j ^ (∑ i, (f i).1 j) :=
        Finset.prod_comm.trans
          (Finset.prod_congr rfl fun _ _ ↦ Finset.prod_pow_eq_pow_sum univ _ _)
      have hemb (i j : Fin n) : emb f i j = (f i).1 j := rfl
      simp only [F, hemb, Finset.prod_mul_distrib, Finset.prod_div_distrib]
      dsimp only [S] at hpow_S ⊢; rw [← hpow_S, ← hpow_t]; ring
    · intro c _ hc
      have hnot : ¬ ∀ i : Fin n, ∑ j, c i j ≤ x i := fun hall ↦ hc (Finset.mem_map.mpr
        ⟨fun i ↦ ⟨fun j ↦ c i j, mem_simplexLattice.mpr (hall i)⟩, mem_univ _, rfl⟩)
      push Not at hnot; obtain ⟨i, hi⟩ := hnot
      rw [Finset.prod_eq_zero (mem_univ i) (ascPochhammer_eval_neg_nat_eq_zero_of_lt hi)]; simp
  rw [hmat]; simp_rw [rahmanHypergeom_def, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hc_le : ∑ j, (∑ i, c i j) ≤ N := by rw [Finset.sum_comm]; exact mem_natMatrixSimplex.mp hc
  have hcol : (∑ j, ∑ i, c i j) = ∑ i, ∑ j, c i j := Finset.sum_comm
  dsimp only [S]; rw [mul_assoc, ← hcol, inner_simplexChoose_pochhammer_sum hc_le t]
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [hcol]; ring
/-- Coefficient uniqueness for polynomial functions supported on `simplexLattice n N`. -/
theorem eq_of_sum_monomial_eq_on_simplexLattice {n N : ℕ} {a b : (Fin n → ℕ) → ℝ}
    (h : ∀ t : Fin n → ℝ, ∑ m ∈ simplexLattice n N, a m * (∏ j, t j ^ m j) =
      ∑ m ∈ simplexLattice n N, b m * (∏ j, t j ^ m j)) : ∀ m ∈ simplexLattice n N, a m = b m := by
  let lift (c : (Fin n → ℕ) → ℝ) : MvPolynomial (Fin n) ℝ :=
    ∑ m ∈ simplexLattice n N, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) (c m)
  have heval (c : (Fin n → ℕ) → ℝ) (t : Fin n → ℝ) :
      MvPolynomial.eval t (lift c) = ∑ m ∈ simplexLattice n N, c m * ∏ j, t j ^ m j := by
    simp only [lift, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun m _ ↦ congrArg (c m * ·) ?_
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]; rfl
  have hPQ : lift a = lift b := MvPolynomial.funext fun t ↦ by simpa [heval] using h t
  intro m hm; let d := Finsupp.equivFunOnFinite.symm m
  have hcalc (c : (Fin n → ℕ) → ℝ) : MvPolynomial.coeffAddMonoidHom d (lift c) = c m := by
    simp only [lift, map_sum, MvPolynomial.coeffAddMonoidHom_apply]
    rw [Finset.sum_eq_single m (fun m' _ hm' ↦ ?_) (fun h0 ↦ absurd hm h0)]; · simp [d]
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
    exact fun heq ↦ absurd (Finsupp.equivFunOnFinite.symm.injective heq) hm'
  simpa [hcalc] using congr_arg (MvPolynomial.coeffAddMonoidHom d) hPQ
/-- Weighted monomial uniqueness with multinomial coefficients on `simplexLattice n N`. -/
theorem eq_of_sum_simplexChoose_mul_monomial_eq {n N : ℕ} {a b : (Fin n → ℕ) → ℝ}
    (h : ∀ t : Fin n → ℝ, ∑ m ∈ simplexLattice n N, (simplexChoose N m : ℝ) * a m *
      (∏ j, t j ^ m j) = ∑ m ∈ simplexLattice n N, (simplexChoose N m : ℝ) * b m *
        ∏ j, t j ^ m j) : ∀ m ∈ simplexLattice n N, a m = b m := fun m hm ↦
  mul_left_cancel₀ (Nat.cast_ne_zero.mpr (simplexChoose_pos (mem_simplexLattice.mp hm)).ne')
    (eq_of_sum_monomial_eq_on_simplexLattice h m hm)
/-- Degree-one moment-orthogonality condition on $(\bm{\eta}, \bm{u})$. -/
def IsDegreeOneOrthogonal {n : ℕ} (η : Fin n → ℝ) (u : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ j, ∑ i, η i * u i j = 1) ∧ (∀ j k, j ≠ k → ∑ i, η i * u i j * u i k = 1)
@[simp, grind =] theorem isDegreeOneOrthogonal_iff {n : ℕ} (η : Fin n → ℝ)
    (u : Matrix (Fin n) (Fin n) ℝ) : IsDegreeOneOrthogonal η u ↔
      (∀ j, ∑ i, η i * u i j = 1) ∧ (∀ j k, j ≠ k → ∑ i, η i * u i j * u i k = 1) := Iff.rfl
private theorem sum_coe_simplexLattice {n N : ℕ} (f : (Fin n → ℕ) → ℝ) :
    (∑ x : simplexLattice n N, f x.1) = ∑ x ∈ simplexLattice n N, f x := by
  rw [Finset.univ_eq_attach, Finset.sum_attach]
private theorem sum_mul_bilinear {ι κ : Type*} (s : Finset ι) (t : Finset κ) (w : ι → ℝ)
    (f g : ι → κ → ℝ) : (∑ x ∈ s, w x * ((∑ a ∈ t, f x a) * ∑ b ∈ t, g x b)) =
      ∑ a ∈ t, ∑ b ∈ t, ∑ x ∈ s, w x * f x a * g x b := by
  have hx (x) (_ : x ∈ s) : w x * ((∑ a ∈ t, f x a) * ∑ b ∈ t, g x b) =
      ∑ a ∈ t, ∑ b ∈ t, w x * f x a * g x b := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hx, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
/-- Weighted multinomial sum of $a_0^{N - |\bm{x}|} \prod_i a_i^{x_i}$ on `simplexLattice n N`. -/
theorem sum_multinomWeight_mul_pow_prod {n : ℕ} (N : ℕ) (η : Fin n → ℝ) (a₀ : ℝ) (a : Fin n → ℝ) :
    ∑ x ∈ simplexLattice n N, multinomWeight x N η * (a₀ ^ (N - ∑ i, x i) * ∏ i, a i ^ x i) =
      ((1 - ∑ i, η i) * a₀ + ∑ i, η i * a i) ^ N := by
  rw [add_sum_pow_eq_sum_simplexLattice]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [multinomWeight_def, mul_pow]; simp_rw [mul_pow, Finset.prod_mul_distrib]; ring
/-- Polynomial normalization $\sum_{\bm{x} \in \mathcal{X}} W_n(\bm{x}; N, \bm{\eta}) = 1$. -/
@[simp] theorem sum_multinomWeight {n : ℕ} (N : ℕ) (η : Fin n → ℝ) :
    ∑ x ∈ simplexLattice n N, multinomWeight x N η = 1 := by
  simpa using sum_multinomWeight_mul_pow_prod N η 1 (fun _ ↦ 1)
private theorem sum_coord_mul_multinomWeight_succ {n M : ℕ} (η : Fin n → ℝ) (i : Fin n)
    (f : (Fin n → ℕ) → ℝ) : ∑ x ∈ simplexLattice n (M + 1),
      f x * ((x i : ℝ) * multinomWeight x (M + 1) η) = ((M + 1 : ℕ) : ℝ) * η i *
        ∑ y ∈ simplexLattice n M, f (unitMultiIndex i + y) * multinomWeight y M η := by
  have hs : ∑ j, unitMultiIndex i j ≤ M + 1 := by rw [sum_unitMultiIndex]; omega
  rw [sum_simplexLattice_of_le_eq hs _ (fun x _ hnot ↦ by
      have hx0 : x i = 0 := Nat.eq_zero_of_not_pos fun hpos ↦ hnot fun k ↦ by
        have h1 : 1 ≤ x i := hpos; by_cases hki : k = i <;> simp [unitMultiIndex_apply, hki, h1]
      simp [hx0]),
    show M + 1 - ∑ j, unitMultiIndex i j = M by rw [sum_unitMultiIndex]; omega, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_; have hy_le : ∑ k, y k ≤ M := mem_simplexLattice.mp hy
  let x := unitMultiIndex i + y; let R := M - ∑ k, y k
  have hx_le : ∑ k, x k ≤ M + 1 := by
    simp only [x, Pi.add_apply, Finset.sum_add_distrib, sum_unitMultiIndex]; omega
  have hrem : M + 1 - ∑ k, x k = R := by
    simp only [x, R, Pi.add_apply, Finset.sum_add_distrib, sum_unitMultiIndex]; omega
  have hfp : (∏ k, ((x k).factorial : ℝ)) = (x i : ℝ) * ∏ k, ((y k).factorial : ℝ) := by
    simp_rw [show ∀ k, ((x k).factorial : ℝ) = (if k = i then (x i : ℝ) else 1) *
      ((y k).factorial : ℝ) from fun k ↦ by
        by_cases h : k = i <;> simp [x, unitMultiIndex_apply, h, add_comm 1, Nat.factorial_succ],
      Finset.prod_mul_distrib]; rw [Finset.prod_eq_single i] <;> simp +contextual
  have hp_eta : (∏ k, η k ^ x k) = η i * ∏ k, η k ^ y k := by
    simp_rw [x, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    rw [show (∏ k, η k ^ unitMultiIndex i k) = η i by
      rw [Finset.prod_eq_single i] <;> simp +contextual]
  have hsx : (simplexChoose (M + 1) x : ℝ) * ((R.factorial : ℝ) *
      ((x i : ℝ) * ∏ k, ((y k).factorial : ℝ))) = ((M + 1 : ℕ) : ℝ) * (M.factorial : ℝ) := by
    rw [← hfp, ← hrem]
    exact_mod_cast (simplexChoose_mul_factorial hx_le).trans (Nat.factorial_succ M)
  have hsy : (simplexChoose M y : ℝ) * ((R.factorial : ℝ) * ∏ k, ((y k).factorial : ℝ)) =
      (M.factorial : ℝ) := by exact_mod_cast simplexChoose_mul_factorial hy_le
  have hab : (x i : ℝ) * (simplexChoose (M + 1) x : ℝ) =
      ((M + 1 : ℕ) : ℝ) * (simplexChoose M y : ℝ) :=
    mul_left_cancel₀ (mul_ne_zero (fac_ne_zero R) (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      fac_ne_zero _)) (by linear_combination hsx - ((M + 1 : ℕ) : ℝ) * hsy)
  change f x * ((x i : ℝ) * multinomWeight x (M + 1) η) =
    ((M + 1 : ℕ) : ℝ) * η i * (f x * multinomWeight y M η)
  rw [multinomWeight_def, multinomWeight_def, hrem, hp_eta]; dsimp only [R]
  linear_combination f x * η i * (1 - ∑ k, η k) ^ (M - ∑ k, y k) * (∏ k, η k ^ y k) * hab
private theorem coord_eq_zero_of_mem_zero {n : ℕ} {x : Fin n → ℕ} (hx : x ∈ simplexLattice n 0)
    (i : Fin n) : x i = 0 :=
  Finset.sum_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (mem_simplexLattice.mp hx)) i (mem_univ i)
/-- First moment $\sum_{\bm{x} \in \mathcal{X}} x_i W_n(\bm{x}; N, \bm{\eta}) = N \eta_i$. -/
theorem sum_multinomWeight_mul_coord {n : ℕ} (N : ℕ) (η : Fin n → ℝ) (i : Fin n) :
    ∑ x ∈ simplexLattice n N, (x i : ℝ) * multinomWeight x N η = (N : ℝ) * η i := by
  cases N with
  | zero => simp +contextual [coord_eq_zero_of_mem_zero]
  | succ M => simpa using sum_coord_mul_multinomWeight_succ (M := M) η i (fun _ ↦ 1)
/-- Second moment of coordinates with respect to `multinomWeight x N η`. -/
theorem sum_multinomWeight_mul_coord_mul_coord {n : ℕ} (N : ℕ) (η : Fin n → ℝ) (i j : Fin n) :
    ∑ x ∈ simplexLattice n N, (x i : ℝ) * (x j : ℝ) * multinomWeight x N η =
      (N : ℝ) * ((N - 1 : ℕ) : ℝ) * η i * η j + if i = j then (N : ℝ) * η i else 0 := by
  cases N with
  | zero => simp +contextual [coord_eq_zero_of_mem_zero]
  | succ M =>
    let sM := simplexLattice n M
    have hsp : (∑ y ∈ sM, (((unitMultiIndex i + y) j : ℕ) : ℝ) * multinomWeight y M η) =
        (unitMultiIndex i j : ℝ) * (∑ y ∈ sM, multinomWeight y M η) +
          ∑ y ∈ sM, (y j : ℝ) * multinomWeight y M η := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by
        simp only [Pi.add_apply, Nat.cast_add, unitMultiIndex_apply]; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun x _ ↦ show (x i : ℝ) * (x j : ℝ) * multinomWeight x (M + 1) η =
        (x j : ℝ) * ((x i : ℝ) * multinomWeight x (M + 1) η) by ring),
      sum_coord_mul_multinomWeight_succ (M := M) η i (fun x ↦ (x j : ℝ)), hsp,
      sum_multinomWeight_mul_coord, sum_multinomWeight, mul_one]
    by_cases hij : i = j; · subst hij; simp; ring
    simp [hij, Ne.symm hij]; ring
private theorem sum_multinomWeight_mul_linear {n : ℕ} (N : ℕ) (η c : Fin n → ℝ) :
    ∑ x ∈ simplexLattice n N, multinomWeight x N η * (∑ a, c a * (x a : ℝ)) =
      (N : ℝ) * ∑ a, η a * c a := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  trans (c a * ∑ x ∈ simplexLattice n N, (x a : ℝ) * multinomWeight x N η)
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [sum_multinomWeight_mul_coord]; ring
/-- Expectation of $P_{\bm{e}_j}$ under `simplexMultinomDist N η` for $1 \le N$. -/
theorem sum_simplexMultinomDist_mul_unitMultiIndex {n N : ℕ} (hN : 1 ≤ N) (η : Fin n → ℝ)
    (u : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    ∑ x : simplexLattice n N, simplexMultinomDist N η x * rahmanPolyVec N u (unitMultiIndex j) x =
      1 - ∑ i, η i * u i j := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [simplexMultinomDist_apply, rahmanPolyVec_unitMultiIndex_apply hN]
  rw [sum_coe_simplexLattice (fun x ↦ multinomWeight x N η * (1 - (N : ℝ)⁻¹ * ∑ i, u i j * x i))]
  simp_rw [show ∀ x : Fin n → ℕ, multinomWeight x N η * (1 - (N : ℝ)⁻¹ * ∑ i, u i j * (x i : ℝ)) =
      multinomWeight x N η - (N : ℝ)⁻¹ * (multinomWeight x N η * ∑ i, u i j * (x i : ℝ))
    from fun _ ↦ by ring, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_multinomWeight,
    sum_multinomWeight_mul_linear, inv_mul_cancel_left₀ hN0]
/-- Bilinear generating-function expectation identity under `IsDegreeOneOrthogonal η u`. -/
theorem sum_multinomWeight_mul_rahmanGenFun_mul_rahmanGenFun {n : ℕ} (N : ℕ) {η : Fin n → ℝ}
    {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsDegreeOneOrthogonal η u) (t s : Fin n → ℝ) :
    ∑ x ∈ simplexLattice n N, multinomWeight x N η * rahmanGenFun N u x t * rahmanGenFun N u x s =
      (1 + ∑ j, ((∑ i, η i * u i j ^ 2) - 1) * t j * s j) ^ N := by
  rcases (isDegreeOneOrthogonal_iff η u).mp hu with ⟨hu1, hu2⟩
  rw [Finset.sum_congr rfl fun x _ ↦ show
      multinomWeight x N η * rahmanGenFun N u x t * rahmanGenFun N u x s =
        multinomWeight x N η * (((1 + ∑ j, t j) * (1 + ∑ k, s k)) ^ (N - ∑ i, x i) *
          ∏ i, (genLinearFactor u i t * genLinearFactor u i s) ^ x i) by
    rw [rahmanGenFun_eq_mul_prod, rahmanGenFun_eq_mul_prod, mul_pow]
    simp_rw [mul_pow, Finset.prod_mul_distrib]; ring, sum_multinomWeight_mul_pow_prod]; congr 1
  have hg (v : Fin n → ℝ) (i : Fin n) :
      genLinearFactor u i v = (1 + ∑ j, v j) - ∑ j, u i j * v j := by
    rw [genLinearFactor_def]
    have : (∑ j, (1 - u i j) * v j) = (∑ j, v j) - ∑ j, u i j * v j := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  let T := 1 + ∑ j, t j; let S := 1 + ∑ k, s k; simp_rw [hg t, hg s]
  have hex : (∑ i, η i * ((T - ∑ j, u i j * t j) * (S - ∑ k, u i k * s k))) =
      (∑ i, η i) * (T * S) - S * (∑ i, η i * ∑ j, u i j * t j) - T *
        (∑ i, η i * ∑ k, u i k * s k) + ∑ i, η i * ((∑ j, u i j * t j) * ∑ k, u i k * s k) := by
    simp_rw [show ∀ i, η i * ((T - ∑ j, u i j * t j) * (S - ∑ k, u i k * s k)) =
        η i * (T * S) - S * (η i * ∑ j, u i j * t j) - T * (η i * ∑ k, u i k * s k) +
          η i * ((∑ j, u i j * t j) * ∑ k, u i k * s k) from fun _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hlin (v : Fin n → ℝ) : (∑ i, η i * ∑ j, u i j * v j) = ∑ j, v j := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, hu1, one_mul]
  have hquad : (∑ i, η i * ((∑ j, u i j * t j) * ∑ k, u i k * s k)) =
      (∑ j, t j) * (∑ k, s k) + ∑ j, ((∑ i, η i * u i j ^ 2) - 1) * t j * s j := by
    rw [sum_mul_bilinear univ univ η (fun i j ↦ u i j * t j) (fun i k ↦ u i k * s k)]
    have hk (j k : Fin n) : (∑ i, η i * (u i j * t j) * (u i k * s k)) =
        t j * s k + (if k = j then ((∑ i, η i * u i j ^ 2) - 1) * t j * s j else 0) := by
      trans ((∑ i, η i * u i j * u i k) * t j * s k)
      · rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · by_cases hkj : k = j
        · subst hkj; simp only [ite_true]
          rw [show (∑ i, η i * u i k * u i k) = ∑ i, η i * u i k ^ 2 from
            Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
        · simp only [hkj, ite_false, add_zero, hu2 j k (Ne.symm hkj), one_mul]
    simp_rw [hk, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', mem_univ, ite_true]
    rw [← Finset.sum_mul]
  change (1 - ∑ i, η i) * (T * S) + (∑ i, η i * ((T - _) * (S - _))) = _
  rw [hex, hlin t, hlin s, hquad]; dsimp only [T, S]; ring
private theorem inner_rahmanPolyVec_eq {n N : ℕ} {η : Fin n → ℝ} {u : Matrix (Fin n) (Fin n) ℝ}
    (hu : IsDegreeOneOrthogonal η u) {m m' : Fin n → ℕ} (hm : m ∈ simplexLattice n N)
    (hm' : m' ∈ simplexLattice n N) :
    ∑ x : simplexLattice n N, simplexMultinomDist N η x * rahmanPolyVec N u m x *
      rahmanPolyVec N u m' x = if m' = m then (simplexChoose N m : ℝ)⁻¹ *
        ∏ j, ((∑ i, η i * u i j ^ 2) - 1) ^ m j else 0 := by
  let X := simplexLattice n N; let c : Fin n → ℝ := fun j ↦ (∑ i, η i * u i j ^ 2) - 1
  let I (p q : Fin n → ℕ) : ℝ := (simplexChoose N p : ℝ) * (simplexChoose N q : ℝ) *
    ∑ x : X, simplexMultinomDist N η x * rahmanPolyVec N u p x * rahmanPolyVec N u q x
  have hgen (t s : Fin n → ℝ) :
      (∑ p ∈ X, (∑ q ∈ X, I p q * ∏ j, s j ^ q j) * ∏ j, t j ^ p j) =
      ∑ p ∈ X, (∑ q ∈ X, (if q = p then (simplexChoose N p : ℝ) * ∏ j, c j ^ p j else 0) *
        ∏ j, s j ^ q j) * ∏ j, t j ^ p j := by
    have hlhs : ∑ x ∈ X, multinomWeight x N η * rahmanGenFun N u x t * rahmanGenFun N u x s =
        ∑ p ∈ X, (∑ q ∈ X, I p q * ∏ j, s j ^ q j) * ∏ j, t j ^ p j := by
      rw [← sum_coe_simplexLattice (fun x ↦
          multinomWeight x N η * rahmanGenFun N u x t * rahmanGenFun N u x s),
        Finset.sum_congr rfl fun x _ ↦ by
          rw [mul_assoc, rahmanGenFun_eq_sum u (mem_simplexLattice.mp x.2) t,
            rahmanGenFun_eq_sum u (mem_simplexLattice.mp x.2) s],
        sum_mul_bilinear univ X (fun x : X ↦ multinomWeight x.1 N η)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [I, simplexMultinomDist_apply, rahmanPolyVec_apply, Finset.mul_sum,
        Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrhs : (1 + ∑ j, c j * t j * s j) ^ N = ∑ p ∈ X, (∑ q ∈ X,
        (if q = p then (simplexChoose N p : ℝ) * ∏ j, c j ^ p j else 0) * ∏ j, s j ^ q j) *
        ∏ j, t j ^ p j := by
      rw [add_sum_pow_eq_sum_simplexLattice]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.sum_eq_single p (fun q _ hqp ↦ by simp [hqp]) (fun h0 ↦ absurd hp h0)]
      simp only [ite_true, one_pow, mul_one]; simp_rw [mul_pow, Finset.prod_mul_distrib]; ring
    rw [← hlhs, ← hrhs]; exact sum_multinomWeight_mul_rahmanGenFun_mul_rahmanGenFun N hu t s
  have h := eq_of_sum_monomial_eq_on_simplexLattice
    (fun s ↦ eq_of_sum_monomial_eq_on_simplexLattice (fun t ↦ hgen t s) m hm) m' hm'
  have hcm : (simplexChoose N m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (simplexChoose_pos (mem_simplexLattice.mp hm)).ne'
  have hcm' : (simplexChoose N m' : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (simplexChoose_pos (mem_simplexLattice.mp hm')).ne'
  refine mul_left_cancel₀ (mul_ne_zero hcm hcm') (h.trans ?_)
  by_cases heq : m' = m; · subst heq; simp only [ite_true]; dsimp only [c]; field_simp [hcm]
  simp [heq]
/-- Full orthogonality of $P_{\bm{m}}$ on $\mathcal{X}$ under `IsDegreeOneOrthogonal η u`. -/
theorem rahmanPolyVec_orthogonal {n N : ℕ} {η : Fin n → ℝ} {u : Matrix (Fin n) (Fin n) ℝ}
    (hu : IsDegreeOneOrthogonal η u) {m m' : Fin n → ℕ} (hm : m ∈ simplexLattice n N)
    (hm' : m' ∈ simplexLattice n N) (hne : m ≠ m') :
    ∑ x : simplexLattice n N, simplexMultinomDist N η x * rahmanPolyVec N u m x *
      rahmanPolyVec N u m' x = 0 := by
  rw [inner_rahmanPolyVec_eq hu hm hm', ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne]
/-- Equivalence between degree-one polynomial orthogonality and `IsDegreeOneOrthogonal η u`. -/
theorem degreeOne_orthogonality_iff {n N : ℕ} (hN : 1 ≤ N) (η : Fin n → ℝ)
    (u : Matrix (Fin n) (Fin n) ℝ) :
    ((∀ j, ∑ x : simplexLattice n N,
        simplexMultinomDist N η x * rahmanPolyVec N u (unitMultiIndex j) x = 0) ∧
      (∀ j k, j ≠ k → ∑ x : simplexLattice n N, simplexMultinomDist N η x *
        rahmanPolyVec N u (unitMultiIndex j) x * rahmanPolyVec N u (unitMultiIndex k) x = 0)) ↔
      IsDegreeOneOrthogonal η u := by
  rw [isDegreeOneOrthogonal_iff, show (∀ j, ∑ x : simplexLattice n N,
      simplexMultinomDist N η x * rahmanPolyVec N u (unitMultiIndex j) x = 0) ↔
      ∀ j, ∑ i, η i * u i j = 1 from forall_congr' fun j ↦ by
    rw [sum_simplexMultinomDist_mul_unitMultiIndex hN]; constructor <;> intro h <;> linarith]
  refine and_congr_right fun hu1 ↦ ⟨fun h2 j k hjk ↦ ?_, fun hu2 j k hjk ↦ ?_⟩
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let L (q : Fin n) (x : Fin n → ℕ) : ℝ := ∑ a, u a q * (x a : ℝ)
    have hL2 : (∑ x ∈ simplexLattice n N, multinomWeight x N η * (L j x * L k x)) =
        (N : ℝ) * ((N : ℝ) - 1) + (N : ℝ) * ∑ a, η a * u a j * u a k := by
      rw [sum_mul_bilinear (simplexLattice n N) univ (fun x ↦ multinomWeight x N η)
        (fun x a ↦ u a j * (x a : ℝ)) (fun x b ↦ u b k * (x b : ℝ))]
      have hb (a b : Fin n) : (∑ x ∈ simplexLattice n N,
          multinomWeight x N η * (u a j * (x a : ℝ)) * (u b k * (x b : ℝ))) =
          ((N : ℝ) * ((N : ℝ) - 1)) * (η a * u a j) * (η b * u b k) +
            if b = a then (N : ℝ) * (η a * u a j * u a k) else 0 := by
        trans ((u a j * u b k) * ∑ x ∈ simplexLattice n N,
          (x a : ℝ) * (x b : ℝ) * multinomWeight x N η)
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · rw [sum_multinomWeight_mul_coord_mul_coord, Nat.cast_sub hN, Nat.cast_one]
          by_cases hab : a = b; · subst hab; simp; ring
          simp [hab, Ne.symm hab]; ring
      simp_rw [hb, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', mem_univ,
        ite_true, hu1 k, mul_one]; rw [← Finset.mul_sum, ← Finset.mul_sum, hu1 j, mul_one]
    have h0 := h2 j k hjk
    simp only [simplexMultinomDist_apply, rahmanPolyVec_unitMultiIndex_apply hN] at h0
    rw [sum_coe_simplexLattice (fun x ↦ multinomWeight x N η *
      (1 - (N : ℝ)⁻¹ * L j x) * (1 - (N : ℝ)⁻¹ * L k x))] at h0
    simp_rw [show ∀ x, multinomWeight x N η * (1 - (N : ℝ)⁻¹ * L j x) * (1 - (N : ℝ)⁻¹ * L k x) =
        multinomWeight x N η - (N : ℝ)⁻¹ * (multinomWeight x N η * L j x) -
          (N : ℝ)⁻¹ * (multinomWeight x N η * L k x) +
          ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) * (multinomWeight x N η * (L j x * L k x)) from fun _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_multinomWeight, hL2,
      L, sum_multinomWeight_mul_linear, hu1 j, hu1 k] at h0
    rw [show (1 : ℝ) - (N : ℝ)⁻¹ * ((N : ℝ) * 1) - (N : ℝ)⁻¹ * ((N : ℝ) * 1) + (N : ℝ)⁻¹ *
        (N : ℝ)⁻¹ * ((N : ℝ) * ((N : ℝ) - 1) + (N : ℝ) * ∑ a, η a * u a j * u a k) =
        (N : ℝ)⁻¹ * ((∑ a, η a * u a j * u a k) - 1) by field_simp [hN0]; ring,
      mul_eq_zero, inv_eq_zero] at h0; linarith [h0.resolve_left hN0]
  · refine rahmanPolyVec_orthogonal ((isDegreeOneOrthogonal_iff η u).mpr ⟨hu1, hu2⟩)
      (unitMultiIndex_mem_simplexLattice hN j) (unitMultiIndex_mem_simplexLattice hN k) ?_
    exact fun heq ↦ by have hj := congr_fun heq j; simp [unitMultiIndex_apply, hjk] at hj
/-- Explicit squared-norm formula for $P_{\bm{m}}(\cdot; \bm{u})$ on $\mathcal{X}$. -/
theorem rahmanPolyVec_norm_sq {n N : ℕ} {η : Fin n → ℝ} {u : Matrix (Fin n) (Fin n) ℝ}
    (hu : IsDegreeOneOrthogonal η u) {m : Fin n → ℕ} (hm : m ∈ simplexLattice n N) :
    ∑ x : simplexLattice n N, simplexMultinomDist N η x * (rahmanPolyVec N u m x) ^ 2 =
      (simplexChoose N m : ℝ)⁻¹ * ∏ j, ((∑ i, η i * u i j ^ 2) - 1) ^ m j := by
  simpa [sq, mul_assoc] using inner_rahmanPolyVec_eq hu hm hm
/-- Sum-of-squares decomposition of $\sum_i \eta_i u_{ij}^2 - 1$. -/
theorem sum_eta_mul_sq_sub_one_eq {n : ℕ} {η : Fin n → ℝ} {u : Matrix (Fin n) (Fin n) ℝ}
    (hu : IsDegreeOneOrthogonal η u) (j : Fin n) :
    (∑ i, η i * u i j ^ 2) - 1 = (1 - ∑ i, η i) + ∑ i, η i * (u i j - 1) ^ 2 := by
  have hu1 := ((isDegreeOneOrthogonal_iff η u).mp hu).1 j
  simp_rw [show ∀ i, η i * (u i j - 1) ^ 2 = η i * u i j ^ 2 - 2 * (η i * u i j) + η i from
    fun _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hu1]; ring
/-- Strict positivity of $\sum_i \eta_i u_{ij}^2 - 1$ for $0 < \eta_i$ and $\sum_i \eta_i < 1$. -/
theorem sum_eta_mul_sq_sub_one_pos {n : ℕ} {η : Fin n → ℝ} {u : Matrix (Fin n) (Fin n) ℝ}
    (hη₀ : ∀ i, 0 < η i) (hη₁ : ∑ i, η i < 1) (hu : IsDegreeOneOrthogonal η u) (j : Fin n) :
    0 < (∑ i, η i * u i j ^ 2) - 1 := by
  rw [sum_eta_mul_sq_sub_one_eq hu j]; exact add_pos_of_pos_of_nonneg (sub_pos.mpr hη₁)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (le_of_lt (hη₀ i)) (sq_nonneg _))
/-- Strict positivity of the squared norm of $P_{\bm{m}}$ on $\mathcal{X}$. -/
theorem rahmanPolyVec_norm_sq_pos {n N : ℕ} {η : Fin n → ℝ} {u : Matrix (Fin n) (Fin n) ℝ}
    (hη₀ : ∀ i, 0 < η i) (hη₁ : ∑ i, η i < 1) (hu : IsDegreeOneOrthogonal η u) {m : Fin n → ℕ}
    (hm : m ∈ simplexLattice n N) :
    0 < ∑ x : simplexLattice n N, simplexMultinomDist N η x * (rahmanPolyVec N u m x) ^ 2 := by
  rw [rahmanPolyVec_norm_sq hu hm]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (simplexChoose_pos (mem_simplexLattice.mp hm))))
    (Finset.prod_pos fun j _ ↦ pow_pos (sum_eta_mul_sq_sub_one_pos hη₀ hη₁ hu j) _)
/-- Linear independence of $\{P_{\bm{m}}(\cdot; \bm{u})\}$ on $\mathcal{X}$. -/
theorem linearIndependent_rahmanPolyVec {n N : ℕ} {η : Fin n → ℝ} {u : Matrix (Fin n) (Fin n) ℝ}
    (hη₀ : ∀ i, 0 < η i) (hη₁ : ∑ i, η i < 1) (hu : IsDegreeOneOrthogonal η u) :
    LinearIndependent ℝ (fun m : simplexLattice n N ↦ rahmanPolyVec N u m.1) := by
  rw [Fintype.linearIndependent_iff]; intro g hg m₀
  have hz : ∑ m : simplexLattice n N, g m * (∑ x : simplexLattice n N,
      simplexMultinomDist N η x * rahmanPolyVec N u m.1 x * rahmanPolyVec N u m₀.1 x) = 0 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hx : (∑ m : simplexLattice n N, g m * rahmanPolyVec N u m.1 x) = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hg x
    trans (simplexMultinomDist N η x * (∑ m, g m * rahmanPolyVec N u m.1 x) *
      rahmanPolyVec N u m₀.1 x)
    · rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [hx, mul_zero, zero_mul]
  rw [Finset.sum_eq_single m₀ (fun m _ hm ↦ by
      rw [rahmanPolyVec_orthogonal hu m.2 m₀.2 (Subtype.ext_iff.not.mp hm), mul_zero])
    (by simp)] at hz
  exact (mul_eq_zero.mp hz).resolve_right
    (by simpa [sq, mul_assoc] using (rahmanPolyVec_norm_sq_pos hη₀ hη₁ hu m₀.2).ne')
/-- Orthogonal basis of `simplexLattice n N → ℝ` formed by $\{P_{\bm{m}}(\cdot; \bm{u})\}$. -/
def rahmanPolyBasis {n N : ℕ} {η : Fin n → ℝ} {u : Matrix (Fin n) (Fin n) ℝ}
    (hη₀ : ∀ i, 0 < η i) (hη₁ : ∑ i, η i < 1) (hu : IsDegreeOneOrthogonal η u) :
    Module.Basis (simplexLattice n N) ℝ (simplexLattice n N → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_rahmanPolyVec hη₀ hη₁ hu)
    (Module.finrank_fintype_fun_eq_card ℝ).symm
@[simp] theorem coe_rahmanPolyBasis {n N : ℕ} {η : Fin n → ℝ} {u : Matrix (Fin n) (Fin n) ℝ}
    (hη₀ : ∀ i, 0 < η i) (hη₁ : ∑ i, η i < 1) (hu : IsDegreeOneOrthogonal η u) :
    ⇑(rahmanPolyBasis hη₀ hη₁ hu) = fun m : simplexLattice n N ↦ rahmanPolyVec N u m.1 :=
  coe_basisOfLinearIndependentOfCardEqFinrank _ _

end Papers.arxiv_2310_17853
