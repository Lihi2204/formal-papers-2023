module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Doolittle, Alex McDonough,
   "Fragmenting any Parallelepiped into a Signed Tiling", arXiv:2307.07900,
   https://arxiv.org/abs/2307.07900, DOI: https://doi.org/10.1007/s00454-024-00664-8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2307_07900.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Cramer's Rule Identities and Half-Open Zonotope Decomposition

This module formalizes in Lean under standard Lean axioms Section 5.4 of Joseph Doolittle and Alex
McDonough, *Fragmenting any Parallelepiped into a Signed Tiling* (`arXiv:2307.07900`):

1. **Cramer's rule and column-shifted determinant form**: division-free and `IsUnit`-guarded forms
   of Cramer's rule (`cramer_mul_det`, `cramer_eq_det_div_det`), column-rearrangement sign identity
   (`det_updateCol_castSucc_last`), and the shifted minor formula (`cramer_submatrix_succAbove`).
2. **Alternating minor kernel vector and one-dimensional kernel proportionality**: definition of
   `cramerKernelVec`, the alternating minor column relation
   (`sum_neg_one_pow_det_submatrix_smul_col`, `mulVec_cramerKernelVec_eq_zero`), rank-`k` kernel
   dimensionality (`finrank_ker_mulVecLin_eq_one_of_rank_eq`), nonvanishing
   (`cramerKernelVec_ne_zero_of_rank_eq`), proportionality
   (`exists_ne_zero_eq_smul_cramerKernelVec`), vanishing-entry characterization
   (`apply_eq_zero_iff_det_submatrix_eq_zero`), and singular piece emptiness
   (`halfOpenParallelepiped_submatrix_eq_empty_of_apply_eq_zero`).
3. **Half-open zonotope decomposition**: kernel-oriented piece `doubleCoverPiece`, binary `if`
   characterizations for `h` and `-h` (`doubleCoverPiece_eq_ite`, `doubleCoverPiece_neg_eq_ite`),
   pairwise disjointness (`pairwise_disjoint_doubleCoverPiece`), union identity
   (`iUnion_doubleCoverPiece_eq_halfOpenZonotope`), combined partition theorem
   (`doubleCover_halfOpenZonotope`), and indicator-sum identity (`sum_supportInd_doubleCoverPiece`).

## Main declarations

* `Papers.arxiv_2307_07900.cramer_mul_det`, `cramer_eq_det_div_det`,
  `det_updateCol_castSucc_last`, `cramer_submatrix_succAbove_mul_det`,
  `cramer_submatrix_succAbove`
* `Papers.arxiv_2307_07900.cramerKernelVec`, `mulVec_cramerKernelVec_eq_zero`,
  `sum_neg_one_pow_det_submatrix_smul_col`, `finrank_ker_mulVecLin_eq_one_of_rank_eq`,
  `cramerKernelVec_ne_zero_of_rank_eq`, `exists_eq_smul_of_mulVec_eq_zero`,
  `exists_ne_zero_eq_smul_cramerKernelVec`, `apply_eq_zero_iff_det_submatrix_eq_zero`,
  `halfOpenParallelepiped_submatrix_eq_empty_of_apply_eq_zero`
* `Papers.arxiv_2307_07900.doubleCoverPiece`, `doubleCoverPiece_eq_ite`,
  `doubleCoverPiece_neg_eq_ite`, `pairwise_disjoint_doubleCoverPiece`,
  `iUnion_doubleCoverPiece_eq_halfOpenZonotope`, `doubleCover_halfOpenZonotope`,
  `sum_supportInd_doubleCoverPiece`

## Source correspondence

* Section 5.4 ->
  `cramer_mul_det`, `cramer_eq_det_div_det`, `det_updateCol_castSucc_last`,
  `cramer_submatrix_succAbove_mul_det`, `cramer_submatrix_succAbove`
* Section 5.4 -> `cramerKernelVec`, `mulVec_cramerKernelVec_eq_zero`,
  `sum_neg_one_pow_det_submatrix_smul_col`, `finrank_ker_mulVecLin_eq_one_of_rank_eq`,
  `cramerKernelVec_ne_zero_of_rank_eq`, `exists_ne_zero_eq_smul_cramerKernelVec`,
  `apply_eq_zero_iff_det_submatrix_eq_zero`,
  `halfOpenParallelepiped_submatrix_eq_empty_of_apply_eq_zero`
* Section 5.4 -> `doubleCoverPiece`,
  `doubleCoverPiece_eq_ite`, `doubleCoverPiece_neg_eq_ite`, `pairwise_disjoint_doubleCoverPiece`,
  `iUnion_doubleCoverPiece_eq_halfOpenZonotope`, `doubleCover_halfOpenZonotope`,
  `sum_supportInd_doubleCoverPiece`

## Formalization Notes

None.
-/

@[expose] public section

open Function Matrix

namespace Papers.arxiv_2307_07900

/-! ### 1. Cramer's Rule Version 1 and Column-Shifted Minor Identity -/

/-- Division-free Cramer's rule: if $A \mathbf{a} = \mathbf{v}$ for an $n \times n$ real matrix `A`,
then $a_i \det(A)$ equals the determinant obtained by replacing column `i` of `A` with `v`. -/
theorem cramer_mul_det {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {a v : Fin n → ℝ}
    (h : A *ᵥ a = v) (i : Fin n) : a i * A.det = (A.updateCol i v).det := by
  have hv : v = fun k ↦ ∑ j : Fin n, a j • A k j := by
    rw [← h]; ext k; simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hv, Matrix.det_updateCol_sum, smul_eq_mul]

/-- Cramer's rule for invertible real matrices: if $\det(A)$ is a unit and $A \mathbf{a} =
\mathbf{v}$, then $a_i = \det(A_{i \leftarrow \mathbf{v}}) / \det(A)$. -/
theorem cramer_eq_det_div_det {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {a v : Fin n → ℝ}
    (hA : IsUnit A.det) (h : A *ᵥ a = v) (i : Fin n) :
    a i = (A.updateCol i v).det / A.det :=
  (eq_div_iff hA.ne_zero).mpr (cramer_mul_det h i)

/-- Replacing column `i` of the leading $n \times n$ submatrix of an $n \times (n + 1)$ matrix `V`
by the last column of `V` shifts column `i` to the end with sign $(-1)^{n - 1 - i}$. -/
theorem det_updateCol_castSucc_last {n : ℕ} (V : Matrix (Fin n) (Fin (n + 1)) ℝ) (i : Fin n) :
    ((V.submatrix id Fin.castSucc).updateCol i (V.col (Fin.last n))).det =
      (-1 : ℝ) ^ (n - 1 - (i : ℕ)) * (V.submatrix id i.castSucc.succAbove).det := by
  rcases n with _ | m
  · exact i.elim0
  let σ : Equiv.Perm (Fin (m + 1)) := Fin.cycleIcc i (Fin.last m)
  have hsub : ((V.submatrix id Fin.castSucc).updateCol i (V.col (Fin.last (m + 1)))).submatrix
      id σ = V.submatrix id i.castSucc.succAbove := by
    ext row col
    simp only [Matrix.submatrix_apply, id_eq]
    rcases lt_or_ge col i with hlt | hge
    · have hσ : σ col = col := Fin.cycleIcc_of_lt hlt
      rw [hσ, Matrix.updateCol_ne (ne_of_lt hlt), Matrix.submatrix_apply, id_eq,
        Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt)]
    · rcases lt_or_eq_of_le (Fin.le_last col) with hlt_last | rfl
      · have hσ : σ col = col + 1 := Fin.cycleIcc_of_ge_of_lt hge hlt_last
        have hval : ((col + 1 : Fin (m + 1)) : ℕ) = (col : ℕ) + 1 :=
          Fin.val_add_one_of_lt hlt_last
        have hne : col + 1 ≠ i := by
          intro heq
          have hval_eq := congrArg Fin.val heq
          have hle_val : (i : ℕ) ≤ (col : ℕ) := hge
          omega
        have hcast : (col + 1).castSucc = col.succ := Fin.ext (by simp [hval])
        rw [hσ, Matrix.updateCol_ne hne, Matrix.submatrix_apply, id_eq, hcast,
          Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hge)]
      · have hσ : σ (Fin.last m) = i := Fin.cycleIcc_of_last hge
        have hsucc : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp)
        rw [hσ, Matrix.updateCol_self, Matrix.col_apply,
          Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hge), hsucc]
  have hdet := Matrix.det_permute' σ
    ((V.submatrix id Fin.castSucc).updateCol i (V.col (Fin.last (m + 1))))
  rw [hsub, Fin.sign_cycleIcc_of_le (Fin.le_last i), Fin.val_last] at hdet
  have hsign_sq : (-1 : ℝ) ^ (m - (i : ℕ)) * (-1 : ℝ) ^ (m - (i : ℕ)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hcast_sign : ((((-1 : ℤˣ) ^ (m - (i : ℕ)) : ℤˣ) : ℤ) : ℝ) = (-1 : ℝ) ^ (m - (i : ℕ)) := by
    simp
  rw [hcast_sign] at hdet
  have hmul := congrArg ((-1 : ℝ) ^ (m - (i : ℕ)) * ·) hdet
  rw [← mul_assoc, hsign_sq, one_mul] at hmul
  simpa using hmul.symm

/-- Division-free column-shifted Cramer identity for an $n \times (n + 1)$ matrix `V` whose last
column equals `(V.submatrix id Fin.castSucc) *ᵥ a`. -/
theorem cramer_submatrix_succAbove_mul_det {n : ℕ} {V : Matrix (Fin n) (Fin (n + 1)) ℝ}
    {a : Fin n → ℝ} (h : V.submatrix id Fin.castSucc *ᵥ a = V.col (Fin.last n)) (i : Fin n) :
    a i * (V.submatrix id Fin.castSucc).det =
      (-1 : ℝ) ^ (n - 1 - (i : ℕ)) * (V.submatrix id i.castSucc.succAbove).det :=
  (cramer_mul_det h i).trans (det_updateCol_castSucc_last V i)

/-- Column-shifted Cramer's rule expressing `a i` as $(-1)^{n - 1 - i}$ times the $i$-deleted
minor divided by the leading $n \times n$ minor. -/
theorem cramer_submatrix_succAbove {n : ℕ} {V : Matrix (Fin n) (Fin (n + 1)) ℝ}
    {a : Fin n → ℝ} (hA : IsUnit (V.submatrix id Fin.castSucc).det)
    (h : V.submatrix id Fin.castSucc *ᵥ a = V.col (Fin.last n)) (i : Fin n) :
    a i = (-1 : ℝ) ^ (n - 1 - (i : ℕ)) * (V.submatrix id i.castSucc.succAbove).det /
      (V.submatrix id Fin.castSucc).det :=
  (eq_div_iff hA.ne_zero).mpr (cramer_submatrix_succAbove_mul_det h i)

/-! ### 2. Cramer's Rule Version 2 and One-Dimensional Kernel Structure -/

/-- Alternating maximal-minor vector `i ↦ (-1) ^ (i + 1) * det (V.submatrix id i.succAbove)` in the
kernel of an $n \times (n + 1)$ real matrix `V`. -/
noncomputable def cramerKernelVec {n : ℕ} (V : Matrix (Fin n) (Fin (n + 1)) ℝ) : Fin (n + 1) → ℝ :=
  fun i ↦ (-1 : ℝ) ^ ((i : ℕ) + 1) * (V.submatrix id i.succAbove).det

theorem cramerKernelVec_def {n : ℕ} (V : Matrix (Fin n) (Fin (n + 1)) ℝ) :
    cramerKernelVec V =
      fun i : Fin (n + 1) ↦ (-1 : ℝ) ^ ((i : ℕ) + 1) * (V.submatrix id i.succAbove).det := rfl

@[simp, grind =] theorem cramerKernelVec_apply {n : ℕ} (V : Matrix (Fin n) (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) :
    cramerKernelVec V i = (-1 : ℝ) ^ ((i : ℕ) + 1) * (V.submatrix id i.succAbove).det := rfl

/-- For every $n \times (n + 1)$ matrix `V`, `cramerKernelVec V` lies in the right kernel of `V`. -/
theorem mulVec_cramerKernelVec_eq_zero {n : ℕ} (V : Matrix (Fin n) (Fin (n + 1)) ℝ) :
    V *ᵥ cramerKernelVec V = 0 := by
  ext row
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of (Fin.cases (V row) V)
  have hB0 : B.det = 0 := Matrix.det_zero_of_row_eq (Fin.succ_ne_zero row).symm rfl
  have hlap := Matrix.det_succ_row_zero B
  have hsub : ∀ i : Fin (n + 1), B.submatrix Fin.succ i.succAbove = V.submatrix id i.succAbove :=
    fun _ ↦ rfl
  rw [hB0] at hlap
  simp only [Matrix.mulVec, dotProduct, cramerKernelVec_apply, Pi.zero_apply]
  have hsum : (∑ i : Fin (n + 1), V row i *
      ((-1 : ℝ) ^ ((i : ℕ) + 1) * (V.submatrix id i.succAbove).det)) =
      -∑ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) * B 0 i * (B.submatrix Fin.succ i.succAbove).det := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsub i, pow_succ]
    change V row i * ((-1 : ℝ) ^ (i : ℕ) * -1 * (V.submatrix id i.succAbove).det) =
      -((-1 : ℝ) ^ (i : ℕ) * V row i * (V.submatrix id i.succAbove).det)
    ring
  rw [hsum, ← hlap, neg_zero]

/-- Alternating minor linear dependence among the columns of any $n \times (n + 1)$ matrix `V`:
$\sum_{i=0}^{n} (-1)^{i+1} \det(V_{\widehat{i}}) V_i = \mathbf{0}$. -/
theorem sum_neg_one_pow_det_submatrix_smul_col {n : ℕ} (V : Matrix (Fin n) (Fin (n + 1)) ℝ) :
    ∑ i : Fin (n + 1),
      ((-1 : ℝ) ^ ((i : ℕ) + 1) * (V.submatrix id i.succAbove).det) • V.col i = 0 :=
  (mulVec_eq_sum_col V (cramerKernelVec V)).symm.trans (mulVec_cramerKernelVec_eq_zero V)

private theorem mulVec_insertNth {k : ℕ} (V : Matrix (Fin k) (Fin (k + 1)) ℝ)
    (i : Fin (k + 1)) (c : ℝ) (x : Fin k → ℝ) :
    V *ᵥ i.insertNth c x = c • V.col i + V.submatrix id i.succAbove *ᵥ x := by
  rw [mulVec_eq_sum_col, Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same, mulVec_eq_sum_col]
  simp only [Fin.insertNth_apply_succAbove]
  rfl

/-- A $k \times (k + 1)$ real matrix `V` of full row rank `k` has a one-dimensional kernel. -/
theorem finrank_ker_mulVecLin_eq_one_of_rank_eq {k : ℕ} {V : Matrix (Fin k) (Fin (k + 1)) ℝ}
    (hrank : V.rank = k) : Module.finrank ℝ (LinearMap.ker V.mulVecLin) = 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker V.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  change V.rank + Module.finrank ℝ (LinearMap.ker V.mulVecLin) = k + 1 at hrn
  omega

/-- Every vector in the kernel of a rank-`k` matrix `V : Matrix (Fin k) (Fin (k + 1)) ℝ` is a
scalar multiple of any fixed nonzero vector `h` in the kernel of `V`. -/
theorem exists_eq_smul_of_mulVec_eq_zero {k : ℕ} {V : Matrix (Fin k) (Fin (k + 1)) ℝ}
    {h w : Fin (k + 1) → ℝ} (hrank : V.rank = k) (hh_ne : h ≠ 0) (hh_ker : V *ᵥ h = 0)
    (hw_ker : V *ᵥ w = 0) : ∃ α : ℝ, w = α • h := by
  obtain ⟨⟨u, hu_ker⟩, hu_ne, hu_span⟩ :=
    finrank_eq_one_iff'.mp (finrank_ker_mulVecLin_eq_one_of_rank_eq hrank)
  obtain ⟨c₁, hc₁⟩ := hu_span ⟨h, hh_ker⟩
  obtain ⟨c₂, hc₂⟩ := hu_span ⟨w, hw_ker⟩
  have hc₁_val : c₁ • u = h := congrArg Subtype.val hc₁
  have hc₂_val : c₂ • u = w := congrArg Subtype.val hc₂
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ hh_ne (by rw [← hc₁_val, h0, zero_smul])
  refine ⟨c₂ / c₁, ?_⟩
  rw [← hc₂_val, ← hc₁_val, smul_smul, div_mul_cancel₀ _ hc₁_ne]

/-- When a $k \times (k + 1)$ matrix `V` has rank `k`, its alternating minor vector
`cramerKernelVec V` is nonzero. -/
theorem cramerKernelVec_ne_zero_of_rank_eq {k : ℕ} {V : Matrix (Fin k) (Fin (k + 1)) ℝ}
    (hrank : V.rank = k) : cramerKernelVec V ≠ 0 := by
  obtain ⟨⟨u, hu_ker⟩, hu_ne, hu_span⟩ :=
    finrank_eq_one_iff'.mp (finrank_ker_mulVecLin_eq_one_of_rank_eq hrank)
  have hu_ne_val : u ≠ 0 := fun h0 ↦ hu_ne (Subtype.ext h0)
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin (k + 1), u i ≠ 0 := by
    by_contra! hall; exact hu_ne_val (funext hall)
  have hdet_ne : (V.submatrix id i₀.succAbove).det ≠ 0 := by
    intro hdet0
    obtain ⟨y, hy_ne, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let z : Fin (k + 1) → ℝ := i₀.insertNth 0 y
    have hz_ker : V *ᵥ z = 0 := by simp [z, mulVec_insertNth, hy0]
    obtain ⟨c, hc⟩ := hu_span ⟨z, hz_ker⟩
    have hcz : c • u = z := congrArg Subtype.val hc
    have hc0 : c = 0 := by
      have hi := congrFun hcz i₀
      simp only [Pi.smul_apply, smul_eq_mul, z, Fin.insertNth_apply_same] at hi
      exact (mul_eq_zero.mp hi).resolve_right hi₀
    apply hy_ne; ext j
    have hj := congrFun hcz (i₀.succAbove j)
    simpa [hc0, z] using hj.symm
  intro hzero
  have hi := congrFun hzero i₀
  simp only [cramerKernelVec_apply, Pi.zero_apply, mul_eq_zero] at hi
  rcases hi with hpow | hdet
  · exact pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0) hpow
  · exact hdet_ne hdet

/-- Every nonzero vector `h` in the kernel of a rank-`k` matrix `V : Matrix (Fin k) (Fin (k + 1)) ℝ`
is a nonzero scalar multiple of `cramerKernelVec V`. -/
theorem exists_ne_zero_eq_smul_cramerKernelVec {k : ℕ} {V : Matrix (Fin k) (Fin (k + 1)) ℝ}
    {h : Fin (k + 1) → ℝ} (hrank : V.rank = k) (hh_ne : h ≠ 0) (hh_ker : V *ᵥ h = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ h = c • cramerKernelVec V := by
  obtain ⟨c, rfl⟩ := exists_eq_smul_of_mulVec_eq_zero hrank
    (cramerKernelVec_ne_zero_of_rank_eq hrank) (mulVec_cramerKernelVec_eq_zero V) hh_ker
  exact ⟨c, fun hc ↦ hh_ne (by simp [hc]), rfl⟩

/-- For any nonzero kernel vector `h` of a rank-`k` matrix `V : Matrix (Fin k) (Fin (k + 1)) ℝ`,
coordinate `h i` vanishes if and only if the $i$-deleted minor $\det(V_{\widehat{i}})$ vanishes. -/
theorem apply_eq_zero_iff_det_submatrix_eq_zero {k : ℕ} {V : Matrix (Fin k) (Fin (k + 1)) ℝ}
    {h : Fin (k + 1) → ℝ} (hrank : V.rank = k) (hh_ne : h ≠ 0) (hh_ker : V *ᵥ h = 0)
    (i : Fin (k + 1)) : h i = 0 ↔ (V.submatrix id i.succAbove).det = 0 := by
  obtain ⟨c, hc, rfl⟩ := exists_ne_zero_eq_smul_cramerKernelVec hrank hh_ne hh_ker
  have hpow : (-1 : ℝ) ^ ((i : ℕ) + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  simp [Pi.smul_apply, smul_eq_mul, hc, hpow]

/-- When `V` has rank `k`, `w''` is column-generic for `V`, and `h` is a nonzero vector in the
kernel of `V`, any index `i` with `h i = 0` yields an empty half-open parallelepiped
$\Pi(V_{\widehat{i}})$. -/
theorem halfOpenParallelepiped_submatrix_eq_empty_of_apply_eq_zero {k : ℕ}
    {V : Matrix (Fin k) (Fin (k + 1)) ℝ} {w'' : Fin k → ℝ} {h : Fin (k + 1) → ℝ}
    (hrank : V.rank = k) (hw : IsColGeneric V w'') (hh_ne : h ≠ 0) (hh_ker : V *ᵥ h = 0)
    {i : Fin (k + 1)} (hi : h i = 0) :
    halfOpenParallelepiped (V.submatrix id i.succAbove) w'' = ∅ := by
  have hdet0 : (V.submatrix id i.succAbove).det = 0 :=
    (apply_eq_zero_iff_det_submatrix_eq_zero hrank hh_ne hh_ker i).mp hi
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact absurd (Matrix.det_fin_zero.symm.trans hdet0) one_ne_zero
  · exact halfOpenParallelepiped_eq_empty_of_not_isUnit_det hk
      (hw.submatrix_cols (Fin.succAboveEmb i)) (by simp [hdet0])

/-! ### 3. Half-Open Zonotope Decomposition -/

/-- The `i`-th piece in the kernel-oriented decomposition of `halfOpenZonotope V w''`:
$\Pi(V_{\widehat{i}})$ when `h i < 0`, $\Pi(V_{\widehat{i}}) + V_i$ when `0 < h i`, and $\emptyset$
when `h i = 0`. -/
noncomputable def doubleCoverPiece {k : ℕ} (V : Matrix (Fin k) (Fin (k + 1)) ℝ) (w'' : Fin k → ℝ)
    (h : Fin (k + 1) → ℝ) (i : Fin (k + 1)) : Set (Fin k → ℝ) :=
  if h i < 0 then
    halfOpenParallelepiped (V.submatrix id i.succAbove) w''
  else if 0 < h i then
    (· + V.col i) '' halfOpenParallelepiped (V.submatrix id i.succAbove) w''
  else ∅

theorem doubleCoverPiece_def {k : ℕ} (V : Matrix (Fin k) (Fin (k + 1)) ℝ) (w'' : Fin k → ℝ)
    (h : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    doubleCoverPiece V w'' h i =
      if h i < 0 then halfOpenParallelepiped (V.submatrix id i.succAbove) w''
      else if 0 < h i then (· + V.col i) '' halfOpenParallelepiped (V.submatrix id i.succAbove) w''
      else ∅ := rfl

theorem doubleCoverPiece_of_neg {k : ℕ} (V : Matrix (Fin k) (Fin (k + 1)) ℝ) (w'' : Fin k → ℝ)
    {h : Fin (k + 1) → ℝ} {i : Fin (k + 1)} (hi : h i < 0) :
    doubleCoverPiece V w'' h i = halfOpenParallelepiped (V.submatrix id i.succAbove) w'' := by
  rw [doubleCoverPiece_def, ite_eq_left hi]

theorem doubleCoverPiece_of_pos {k : ℕ} (V : Matrix (Fin k) (Fin (k + 1)) ℝ) (w'' : Fin k → ℝ)
    {h : Fin (k + 1) → ℝ} {i : Fin (k + 1)} (hi : 0 < h i) :
    doubleCoverPiece V w'' h i =
      (· + V.col i) '' halfOpenParallelepiped (V.submatrix id i.succAbove) w'' := by
  rw [doubleCoverPiece_def, ite_eq_right (not_lt_of_gt hi), ite_eq_left hi]

theorem doubleCoverPiece_of_eq_zero {k : ℕ} (V : Matrix (Fin k) (Fin (k + 1)) ℝ) (w'' : Fin k → ℝ)
    {h : Fin (k + 1) → ℝ} {i : Fin (k + 1)} (hi : h i = 0) :
    doubleCoverPiece V w'' h i = ∅ := by
  simp [doubleCoverPiece_def, hi]

/-- Under full row rank and column genericity, `doubleCoverPiece V w'' h i` coincides with the
two-branch `if h i < 0` expression since $\Pi(V_{\widehat{i}}) = \emptyset$ whenever `h i = 0`. -/
theorem doubleCoverPiece_eq_ite {k : ℕ} {V : Matrix (Fin k) (Fin (k + 1)) ℝ}
    {w'' : Fin k → ℝ} {h : Fin (k + 1) → ℝ} (hrank : V.rank = k)
    (hw : IsColGeneric V w'') (hh_ne : h ≠ 0) (hh_ker : V *ᵥ h = 0) (i : Fin (k + 1)) :
    doubleCoverPiece V w'' h i =
      if h i < 0 then halfOpenParallelepiped (V.submatrix id i.succAbove) w''
      else (· + V.col i) '' halfOpenParallelepiped (V.submatrix id i.succAbove) w'' := by
  rcases lt_trichotomy (h i) 0 with hneg | hzero | hpos
  · rw [doubleCoverPiece_of_neg V w'' hneg, ite_eq_left hneg]
  · rw [doubleCoverPiece_of_eq_zero V w'' hzero, ite_eq_right (by simp [hzero]),
      halfOpenParallelepiped_submatrix_eq_empty_of_apply_eq_zero hrank hw hh_ne hh_ker hzero,
      Set.image_empty]
  · rw [doubleCoverPiece_of_pos V w'' hpos, ite_eq_right (not_lt_of_gt hpos)]

/-- Under full row rank and column genericity, negating the kernel vector `h` swaps the translated
and untranslated branches of `doubleCoverPiece`. -/
theorem doubleCoverPiece_neg_eq_ite {k : ℕ} {V : Matrix (Fin k) (Fin (k + 1)) ℝ}
    {w'' : Fin k → ℝ} {h : Fin (k + 1) → ℝ} (hrank : V.rank = k)
    (hw : IsColGeneric V w'') (hh_ne : h ≠ 0) (hh_ker : V *ᵥ h = 0) (i : Fin (k + 1)) :
    doubleCoverPiece V w'' (-h) i =
      if 0 < h i then halfOpenParallelepiped (V.submatrix id i.succAbove) w''
      else (· + V.col i) '' halfOpenParallelepiped (V.submatrix id i.succAbove) w'' := by
  have hneg_ne : -h ≠ 0 := neg_ne_zero.mpr hh_ne
  have hneg_ker : V *ᵥ (-h) = 0 := by rw [Matrix.mulVec_neg, hh_ker, neg_zero]
  simpa [Pi.neg_apply, neg_lt_zero] using doubleCoverPiece_eq_ite hrank hw hneg_ne hneg_ker i

private noncomputable def closedPiece {k : ℕ} (V : Matrix (Fin k) (Fin (k + 1)) ℝ)
    (h : Fin (k + 1) → ℝ) (i : Fin (k + 1)) : Set (Fin k → ℝ) :=
  if h i < 0 then
    closedZonotope (V.submatrix id i.succAbove)
  else if 0 < h i then
    (· + V.col i) '' closedZonotope (V.submatrix id i.succAbove)
  else ∅

private theorem isClosed_closedPiece {k : ℕ} (V : Matrix (Fin k) (Fin (k + 1)) ℝ)
    (h : Fin (k + 1) → ℝ) (i : Fin (k + 1)) : IsClosed (closedPiece V h i) := by
  dsimp only [closedPiece]
  split_ifs
  · exact (isCompact_closedZonotope _).isClosed
  · exact ((isCompact_closedZonotope _).image (continuous_id.add continuous_const)).isClosed
  · exact isClosed_empty

private theorem convex_closedPiece {k : ℕ} (V : Matrix (Fin k) (Fin (k + 1)) ℝ)
    (h : Fin (k + 1) → ℝ) (i : Fin (k + 1)) : Convex ℝ (closedPiece V h i) := by
  dsimp only [closedPiece]
  split_ifs
  · exact convex_closedZonotope _
  · rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, convex_closedZonotope _ hx₁ hx₂ ha hb hab, ?_⟩
    dsimp only
    ext row; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * x₁ row + b * x₂ row + V.col i row
        = a * x₁ row + b * x₂ row + (a + b) * V.col i row := by rw [hab, one_mul]
      _ = a * (x₁ row + V.col i row) + b * (x₂ row + V.col i row) := by ring
  · exact convex_empty

private theorem mem_doubleCoverPiece_iff_eventually_closedPiece {k : ℕ}
    (V : Matrix (Fin k) (Fin (k + 1)) ℝ) (w'' : Fin k → ℝ) (h : Fin (k + 1) → ℝ)
    (i : Fin (k + 1)) (p : Fin k → ℝ) :
    p ∈ doubleCoverPiece V w'' h i ↔
      ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < ε₀ → p + ε • w'' ∈ closedPiece V h i := by
  dsimp only [doubleCoverPiece, closedPiece]
  split_ifs with hneg hpos
  · rw [halfOpenParallelepiped_def, mem_halfOpenZonotope_iff]
  · constructor
    · rintro ⟨p₀, hp₀, rfl⟩
      rw [halfOpenParallelepiped_def, mem_halfOpenZonotope_iff] at hp₀
      obtain ⟨ε₀, hε₀, hp₀⟩ := hp₀
      refine ⟨ε₀, hε₀, fun ε hε hε_lt ↦ ⟨p₀ + ε • w'', hp₀ ε hε hε_lt, ?_⟩⟩
      dsimp only; abel
    · rintro ⟨ε₀, hε₀, hmem⟩
      refine ⟨p - V.col i, ?_, sub_add_cancel p (V.col i)⟩
      rw [halfOpenParallelepiped_def, mem_halfOpenZonotope_iff]
      refine ⟨ε₀, hε₀, fun ε hε hε_lt ↦ ?_⟩
      obtain ⟨q, hq, hq_eq⟩ := hmem ε hε hε_lt
      dsimp only at hq_eq
      have heq : q = p - V.col i + ε • w'' := by
        ext row; have := congrFun hq_eq row; dsimp only [Pi.add_apply, Pi.sub_apply] at this ⊢
        linarith
      rwa [← heq]
  · simp only [Set.mem_empty_iff_false, false_iff, not_exists, not_and]
    intro ε₀ hε₀ hmem
    exact hmem (ε₀ / 2) (half_pos hε₀) (half_lt_self hε₀)

private theorem mem_closedPiece_iff {k : ℕ} (V : Matrix (Fin k) (Fin (k + 1)) ℝ)
    (h : Fin (k + 1) → ℝ) (i : Fin (k + 1)) (q : Fin k → ℝ) :
    q ∈ closedPiece V h i ↔
      ∃ u : Fin (k + 1) → ℝ, (∀ m, 0 ≤ u m ∧ u m ≤ 1) ∧ V *ᵥ u = q ∧
        ((h i < 0 ∧ u i = 0) ∨ (0 < h i ∧ u i = 1)) := by
  constructor
  · intro hq
    dsimp only [closedPiece] at hq
    split_ifs at hq with hneg hpos
    · obtain ⟨x, hx, rfl⟩ := (mem_closedZonotope_iff _ q).mp hq
      refine ⟨i.insertNth 0 x, fun m ↦ ?_, by simp [mulVec_insertNth], Or.inl ⟨hneg, by simp⟩⟩
      refine i.succAboveCases ?_ (fun j ↦ ?_) m
      · simp
      · simpa using hx j
    · obtain ⟨q₀, hq₀, rfl⟩ := hq
      obtain ⟨x, hx, rfl⟩ := (mem_closedZonotope_iff _ q₀).mp hq₀
      refine ⟨i.insertNth 1 x, fun m ↦ ?_, ?_, Or.inr ⟨hpos, by simp⟩⟩
      · refine i.succAboveCases ?_ (fun j ↦ ?_) m
        · simp
        · simpa using hx j
      · dsimp only; rw [mulVec_insertNth, one_smul, add_comm]
    · exact False.elim hq
  · rintro ⟨u, hu, rfl, hcase⟩
    have hu_decomp : i.insertNth (u i) (u ∘ i.succAbove) = u := by
      ext m; refine i.succAboveCases (by simp) (fun j ↦ by simp) m
    have hmul : V *ᵥ u = u i • V.col i + V.submatrix id i.succAbove *ᵥ (u ∘ i.succAbove) := by
      conv_lhs => rw [← hu_decomp]
      exact mulVec_insertNth V i (u i) (u ∘ i.succAbove)
    have hx_Icc : ∀ j : Fin k, 0 ≤ (u ∘ i.succAbove) j ∧ (u ∘ i.succAbove) j ≤ 1 :=
      fun j ↦ hu (i.succAbove j)
    dsimp only [closedPiece]
    rcases hcase with ⟨hneg, hui⟩ | ⟨hpos, hui⟩
    · rw [ite_eq_left hneg, hmul, hui, zero_smul, zero_add, mem_closedZonotope_iff]
      exact ⟨u ∘ i.succAbove, hx_Icc, rfl⟩
    · rw [ite_eq_right (not_lt_of_gt hpos), ite_eq_left hpos]
      refine ⟨V.submatrix id i.succAbove *ᵥ (u ∘ i.succAbove), ?_, ?_⟩
      · rw [mem_closedZonotope_iff]; exact ⟨u ∘ i.succAbove, hx_Icc, rfl⟩
      · dsimp only; rw [hmul, hui, one_smul, add_comm]

private def IsTwoBoundaryWitness {k : ℕ} (V : Matrix (Fin k) (Fin (k + 1)) ℝ)
    (w'' p : Fin k → ℝ) (ε : ℝ) : Prop :=
  ∃ y : Fin (k + 1) → ℝ, (∀ m, 0 ≤ y m ∧ y m ≤ 1) ∧ V *ᵥ y = p + ε • w'' ∧
    ∃ j₁ j₂ : Fin (k + 1), j₁ ≠ j₂ ∧ (y j₁ = 0 ∨ y j₁ = 1) ∧ (y j₂ = 0 ∨ y j₂ = 1)

private theorem finite_isTwoBoundaryWitness {k : ℕ} {V : Matrix (Fin k) (Fin (k + 1)) ℝ}
    {w'' : Fin k → ℝ} (hw : IsColGeneric V w'') (p : Fin k → ℝ) :
    {ε : ℝ | IsTwoBoundaryWitness V w'' p ε}.Finite := by
  let Idx := {pair : Fin (k + 1) × Fin (k + 1) // pair.1 ≠ pair.2} × Bool × Bool
  let S : Idx → Set ℝ := fun idx ↦
    {ε : ℝ | ∃ y : Fin (k + 1) → ℝ, V *ᵥ y = p + ε • w'' ∧
      y idx.1.val.1 = (if idx.2.1 then 1 else 0) ∧
      y idx.1.val.2 = (if idx.2.2 then 1 else 0)}
  have hsub : ∀ idx : Idx, (S idx).Subsingleton := by
    rintro ⟨⟨⟨j₁, j₂⟩, hj⟩, b₁, b₂⟩ ε₁ ⟨y₁, hy₁, hy₁_1, hy₁_2⟩ ε₂ ⟨y₂, hy₂, hy₂_1, hy₂_2⟩
    by_contra hne
    let F : Finset (Fin (k + 1)) := (Finset.univ.erase j₁).erase j₂
    have hj₂_mem : j₂ ∈ (Finset.univ : Finset (Fin (k + 1))).erase j₁ :=
      Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ j₂⟩
    have hcard : F.card < k := by
      have hne_val : (j₁ : ℕ) ≠ (j₂ : ℕ) := Fin.val_ne_of_ne hj
      have hj₁_lt : (j₁ : ℕ) < k + 1 := j₁.isLt
      have hj₂_lt : (j₂ : ℕ) < k + 1 := j₂.isLt
      rw [Finset.card_erase_of_mem hj₂_mem, Finset.card_erase_of_mem (Finset.mem_univ j₁),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hdiff_eq : (ε₁ - ε₂) • w'' = ∑ m ∈ F, (y₁ m - y₂ m) • V.col m := by
      have hmul : V *ᵥ (y₁ - y₂) = (ε₁ - ε₂) • w'' := by
        rw [Matrix.mulVec_sub, hy₁, hy₂, add_sub_add_left_eq_sub, ← sub_smul]
      rw [← hmul, mulVec_eq_sum_col]
      refine (Finset.sum_subset (Finset.subset_univ F) fun m _ hm ↦ ?_).symm
      have hm_eq : m = j₁ ∨ m = j₂ := by
        by_contra! hnot
        exact hm (Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, Finset.mem_univ m⟩⟩)
      rcases hm_eq with rfl | rfl
      · simp [Pi.sub_apply, hy₁_1, hy₂_1]
      · simp [Pi.sub_apply, hy₁_2, hy₂_2]
    have hsmul_mem : (ε₁ - ε₂) • w'' ∈ Submodule.span ℝ (V.col '' (F : Set (Fin (k + 1)))) := by
      rw [hdiff_eq]
      exact Submodule.sum_mem _ fun m hm ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hm, rfl⟩)
    have hw_mem : w'' ∈ Submodule.span ℝ (V.col '' (F : Set (Fin (k + 1)))) := by
      have hinv := Submodule.smul_mem _ (ε₁ - ε₂)⁻¹ hsmul_mem
      rwa [inv_smul_smul₀ (sub_ne_zero.mpr hne)] at hinv
    exact (isColGeneric_def V w'').mp hw F hcard hw_mem
  refine (Set.finite_iUnion fun idx : Idx ↦ (hsub idx).finite).subset fun ε hε ↦ ?_
  obtain ⟨y, -, hy_eq, j₁, j₂, hj, hc₁, hc₂⟩ := hε
  refine Set.mem_iUnion.mpr ?_
  rcases hc₁ with h1 | h1 <;> rcases hc₂ with h2 | h2
  · exact ⟨(⟨(j₁, j₂), hj⟩, false, false), y, hy_eq, by simp [h1], by simp [h2]⟩
  · exact ⟨(⟨(j₁, j₂), hj⟩, false, true), y, hy_eq, by simp [h1], by simp [h2]⟩
  · exact ⟨(⟨(j₁, j₂), hj⟩, true, false), y, hy_eq, by simp [h1], by simp [h2]⟩
  · exact ⟨(⟨(j₁, j₂), hj⟩, true, true), y, hy_eq, by simp [h1], by simp [h2]⟩

private theorem exists_pos_forall_not_isTwoBoundaryWitness {k : ℕ}
    {V : Matrix (Fin k) (Fin (k + 1)) ℝ} {w'' : Fin k → ℝ} (hw : IsColGeneric V w'')
    (p : Fin k → ℝ) :
    ∃ δ₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < δ₀ → ¬ IsTwoBoundaryWitness V w'' p ε := by
  classical
  have hfin := finite_isTwoBoundaryWitness hw p
  let Bpos : Finset ℝ := hfin.toFinset.filter (0 < ·)
  by_cases hne : Bpos.Nonempty
  · refine ⟨Bpos.min' hne, (Finset.mem_filter.mp (Finset.min'_mem Bpos hne)).2,
      fun ε hε hε_lt hbad ↦ ?_⟩
    have hmem : ε ∈ Bpos := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hbad, hε⟩
    exact not_le_of_gt hε_lt (Finset.min'_le Bpos ε hmem)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, one_pos, fun ε hε _ hbad ↦ ?_⟩
    have hmem : ε ∈ Bpos := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hbad, hε⟩
    rw [hne] at hmem
    exact Finset.notMem_empty ε hmem

/-- When `V` has rank `k`, `w''` is column-generic for `V`, and `h` is a nonzero vector in the
kernel of `V`, the sets `doubleCoverPiece V w'' h i` are pairwise disjoint. -/
theorem pairwise_disjoint_doubleCoverPiece {k : ℕ} {V : Matrix (Fin k) (Fin (k + 1)) ℝ}
    {w'' : Fin k → ℝ} {h : Fin (k + 1) → ℝ} (hrank : V.rank = k)
    (hw : IsColGeneric V w'') (hh_ne : h ≠ 0) (hh_ker : V *ᵥ h = 0) :
    Pairwise (Disjoint on doubleCoverPiece V w'' h) := by
  intro i₁ i₂ hne
  refine Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
  obtain ⟨ε₁, hε₁, hc₁⟩ := (mem_doubleCoverPiece_iff_eventually_closedPiece V w'' h i₁ p).mp hp₁
  obtain ⟨ε₂, hε₂, hc₂⟩ := (mem_doubleCoverPiece_iff_eventually_closedPiece V w'' h i₂ p).mp hp₂
  obtain ⟨δ₀, hδ₀, hnot_bad⟩ := exists_pos_forall_not_isTwoBoundaryWitness hw p
  let δ : ℝ := min (min ε₁ ε₂) δ₀
  have hδ_pos : 0 < δ := lt_min (lt_min hε₁ hε₂) hδ₀
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hε_lt_δ : ε < δ := half_lt_self hδ_pos
  have hq₁ := hc₁ ε hε_pos (lt_of_lt_of_le hε_lt_δ (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hq₂ := hc₂ ε hε_pos (lt_of_lt_of_le hε_lt_δ (le_trans (min_le_left _ _) (min_le_right _ _)))
  obtain ⟨u₁, hu₁, hu₁_eq, hcase₁⟩ := (mem_closedPiece_iff V h i₁ (p + ε • w'')).mp hq₁
  obtain ⟨u₂, hu₂, hu₂_eq, hcase₂⟩ := (mem_closedPiece_iff V h i₂ (p + ε • w'')).mp hq₂
  have hdiff_ker : V *ᵥ (u₂ - u₁) = 0 := by rw [Matrix.mulVec_sub, hu₂_eq, hu₁_eq, sub_self]
  obtain ⟨α, hα⟩ := exists_eq_smul_of_mulVec_eq_zero hrank hh_ne hh_ker hdiff_ker
  have hu₂_add : ∀ m : Fin (k + 1), u₂ m = u₁ m + α * h m := fun m ↦ by
    have hm := congrFun hα m
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hm
    linarith
  rcases lt_trichotomy α 0 with hα_neg | rfl | hα_pos
  · have hcoord := hu₂_add i₂
    have hu₁_bds := hu₁ i₂
    rcases hcase₂ with ⟨hi₂_neg, hu₂_0⟩ | ⟨hi₂_pos, hu₂_1⟩
    · linarith [mul_pos_of_neg_of_neg hα_neg hi₂_neg]
    · linarith [mul_neg_of_neg_of_pos hα_neg hi₂_pos]
  · have hu_eq : u₂ = u₁ := funext fun m ↦ by simpa using hu₂_add m
    apply hnot_bad ε hε_pos (lt_of_lt_of_le hε_lt_δ (min_le_right _ _))
    refine ⟨u₁, hu₁, hu₁_eq, i₁, i₂, hne, ?_, ?_⟩
    · rcases hcase₁ with ⟨_, h0⟩ | ⟨_, h1⟩
      · exact Or.inl h0
      · exact Or.inr h1
    · rw [← hu_eq]
      rcases hcase₂ with ⟨_, h0⟩ | ⟨_, h1⟩
      · exact Or.inl h0
      · exact Or.inr h1
  · have hcoord := hu₂_add i₁
    have hu₂_bds := hu₂ i₁
    rcases hcase₁ with ⟨hi₁_neg, hu₁_0⟩ | ⟨hi₁_pos, hu₁_1⟩
    · linarith [mul_neg_of_pos_of_neg hα_pos hi₁_neg]
    · linarith [mul_pos hα_pos hi₁_pos]

private theorem closedZonotope_subset_iUnion_closedPiece {k : ℕ}
    {V : Matrix (Fin k) (Fin (k + 1)) ℝ} {h : Fin (k + 1) → ℝ}
    (hh_ne : h ≠ 0) (hh_ker : V *ᵥ h = 0) :
    closedZonotope V ⊆ ⋃ i : Fin (k + 1), closedPiece V h i := by
  classical
  intro q hq
  obtain ⟨x₀, hx₀, rfl⟩ := (mem_closedZonotope_iff V q).mp hq
  let S : Finset (Fin (k + 1)) := Finset.univ.filter fun m ↦ h m ≠ 0
  have hS_ne : S.Nonempty := by
    obtain ⟨m₀, hm₀⟩ : ∃ m : Fin (k + 1), h m ≠ 0 := by
      by_contra! hall; exact hh_ne (funext hall)
    exact ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, hm₀⟩⟩
  let bound : Fin (k + 1) → ℝ := fun m ↦
    if h m < 0 then x₀ m / -h m else (1 - x₀ m) / h m
  obtain ⟨j, hjS, hj_min⟩ := Finset.exists_min_image S bound hS_ne
  have hj_ne : h j ≠ 0 := (Finset.mem_filter.mp hjS).2
  let ζ : ℝ := bound j
  have hζ_nonneg : 0 ≤ ζ := by
    dsimp only [ζ, bound]
    rcases lt_or_gt_of_ne hj_ne with hneg | hpos
    · rw [ite_eq_left hneg]; exact div_nonneg (hx₀ j).1 (neg_nonneg.mpr (le_of_lt hneg))
    · rw [ite_eq_right (not_lt_of_gt hpos)]
      exact div_nonneg (sub_nonneg.mpr (hx₀ j).2) (le_of_lt hpos)
  let y : Fin (k + 1) → ℝ := x₀ + ζ • h
  have hy_Icc : ∀ m : Fin (k + 1), 0 ≤ y m ∧ y m ≤ 1 := fun m ↦ by
    simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases lt_trichotomy (h m) 0 with hneg | hzero | hpos
    · have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ m, ne_of_lt hneg⟩
      have hle : ζ ≤ x₀ m / -h m := by
        simpa only [bound, ite_eq_left hneg] using hj_min m hmS
      have hmul : ζ * -h m ≤ x₀ m := (le_div_iff₀ (neg_pos.mpr hneg)).mp hle
      have hnonpos : ζ * h m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hζ_nonneg (le_of_lt hneg)
      exact ⟨by linarith, by linarith [(hx₀ m).2]⟩
    · rw [hzero, mul_zero, add_zero]; exact hx₀ m
    · have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ m, ne_of_gt hpos⟩
      have hle : ζ ≤ (1 - x₀ m) / h m := by
        simpa only [bound, ite_eq_right (not_lt_of_gt hpos)] using hj_min m hmS
      have hmul : ζ * h m ≤ 1 - x₀ m := (le_div_iff₀ hpos).mp hle
      have hnonneg : 0 ≤ ζ * h m := mul_nonneg hζ_nonneg (le_of_lt hpos)
      exact ⟨by linarith [(hx₀ m).1], by linarith⟩
  have hy_mul : V *ᵥ y = V *ᵥ x₀ := by
    simp [y, Matrix.mulVec_add, Matrix.mulVec_smul, hh_ker]
  refine Set.mem_iUnion.mpr ⟨j, (mem_closedPiece_iff V h j (V *ᵥ x₀)).mpr ⟨y, hy_Icc, hy_mul, ?_⟩⟩
  rcases lt_or_gt_of_ne hj_ne with hneg | hpos
  · left
    refine ⟨hneg, ?_⟩
    simp only [y, ζ, bound, ite_eq_left hneg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hne_neg : -h j ≠ 0 := neg_ne_zero.mpr hj_ne
    calc x₀ j + x₀ j / -h j * h j = x₀ j - x₀ j / -h j * -h j := by ring
      _ = x₀ j - x₀ j := by rw [div_mul_cancel₀ _ hne_neg]
      _ = 0 := sub_self _
  · right
    refine ⟨hpos, ?_⟩
    simp only [y, ζ, bound, ite_eq_right (not_lt_of_gt hpos), Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [div_mul_cancel₀ _ hj_ne, add_sub_cancel]

/-- For any nonzero vector `h` in the kernel of `V`, the union of `doubleCoverPiece V w'' h i`
over all `i : Fin (k + 1)` equals `halfOpenZonotope V w''`. -/
theorem iUnion_doubleCoverPiece_eq_halfOpenZonotope {k : ℕ}
    {V : Matrix (Fin k) (Fin (k + 1)) ℝ} {w'' : Fin k → ℝ} {h : Fin (k + 1) → ℝ}
    (hh_ne : h ≠ 0) (hh_ker : V *ᵥ h = 0) :
    (⋃ i : Fin (k + 1), doubleCoverPiece V w'' h i) = halfOpenZonotope V w'' := by
  ext p
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hp⟩
    obtain ⟨ε₀, hε₀, hmem⟩ := (mem_doubleCoverPiece_iff_eventually_closedPiece V w'' h i p).mp hp
    rw [mem_halfOpenZonotope_iff]
    refine ⟨ε₀, hε₀, fun ε hε hε_lt ↦ ?_⟩
    obtain ⟨u, hu, hu_eq, -⟩ := (mem_closedPiece_iff V h i (p + ε • w'')).mp (hmem ε hε hε_lt)
    rw [mem_closedZonotope_iff]
    exact ⟨u, hu, hu_eq⟩
  · intro hp
    obtain ⟨ε₀, hε₀, hshift⟩ := (mem_halfOpenZonotope_iff V w'' p).mp hp
    let εSeq : ℕ → ℝ := fun n ↦ ε₀ / ((n : ℝ) + 2)
    have hεSeq_pos : ∀ n : ℕ, 0 < εSeq n := fun n ↦ by dsimp only [εSeq]; positivity
    have hεSeq_lt : ∀ n : ℕ, εSeq n < ε₀ := fun n ↦
      div_lt_self hε₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hcover : ∀ n : ℕ, ∃ i : Fin (k + 1), p + εSeq n • w'' ∈ closedPiece V h i := fun n ↦
      Set.mem_iUnion.mp (closedZonotope_subset_iUnion_closedPiece hh_ne hh_ker
        (hshift (εSeq n) (hεSeq_pos n) (hεSeq_lt n)))
    obtain ⟨i₀, hi₀_inf⟩ :
        ∃ i : Fin (k + 1), {n : ℕ | p + εSeq n • w'' ∈ closedPiece V h i}.Infinite := by
      by_contra! hall_fin
      have huniv : (Set.univ : Set ℕ) =
          ⋃ i : Fin (k + 1), {n : ℕ | p + εSeq n • w'' ∈ closedPiece V h i} := by
        ext n; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
        exact hcover n
      exact Set.infinite_univ (huniv ▸ Set.finite_iUnion hall_fin)
    have htend_div : Filter.Tendsto εSeq Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
    have htend : Filter.Tendsto (fun n : ℕ ↦ p + εSeq n • w'') Filter.atTop (nhds p) :=
      tendsto_pi_nhds.mpr fun row ↦ by
        simpa using (tendsto_const_nhds (x := p row)).add
          (htend_div.mul (tendsto_const_nhds (x := w'' row)))
    have hp_closed : p ∈ closedPiece V h i₀ := by
      by_contra hp_not
      have hev := htend.eventually ((isClosed_closedPiece V h i₀).isOpen_compl.mem_nhds hp_not)
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
      have hsub : {n : ℕ | p + εSeq n • w'' ∈ closedPiece V h i₀} ⊆ Set.Iio M := fun n hn ↦ by
        by_contra hge
        exact hM n (le_of_not_gt hge) hn
      exact hi₀_inf ((Set.finite_Iio M).subset hsub)
    obtain ⟨n₀, hn₀⟩ := hi₀_inf.nonempty
    let εStar : ℝ := εSeq n₀
    have hεStar_pos : 0 < εStar := hεSeq_pos n₀
    refine ⟨i₀, (mem_doubleCoverPiece_iff_eventually_closedPiece V w'' h i₀ p).mpr
      ⟨εStar, hεStar_pos, fun ε hε hε_lt ↦ ?_⟩⟩
    have ha : 0 ≤ 1 - ε / εStar := sub_nonneg.mpr ((div_le_one hεStar_pos).mpr (le_of_lt hε_lt))
    have hb : 0 ≤ ε / εStar := div_nonneg (le_of_lt hε) (le_of_lt hεStar_pos)
    have hab : (1 - ε / εStar) + ε / εStar = 1 := sub_add_cancel 1 (ε / εStar)
    have hconv := convex_closedPiece V h i₀ hp_closed hn₀ ha hb hab
    have hlin : (1 - ε / εStar) • p + (ε / εStar) • (p + εStar • w'') = p + ε • w'' := by
      ext row
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hmul_cancel : ε / εStar * εStar = ε := div_mul_cancel₀ ε (ne_of_gt hεStar_pos)
      calc (1 - ε / εStar) * p row + ε / εStar * (p row + εStar * w'' row)
          = p row + (ε / εStar * εStar) * w'' row := by ring
        _ = p row + ε * w'' row := by rw [hmul_cancel]
    rwa [hlin] at hconv

/-- Half-open zonotope partition: when `V` has rank `k`, `w''` is column-generic for `V`, and `h`
is a nonzero vector in the kernel of `V`, the family `doubleCoverPiece V w'' h` partitions
`halfOpenZonotope V w''` into pairwise disjoint pieces. -/
theorem doubleCover_halfOpenZonotope {k : ℕ} {V : Matrix (Fin k) (Fin (k + 1)) ℝ}
    {w'' : Fin k → ℝ} {h : Fin (k + 1) → ℝ} (hrank : V.rank = k)
    (hw : IsColGeneric V w'') (hh_ne : h ≠ 0) (hh_ker : V *ᵥ h = 0) :
    (⋃ i : Fin (k + 1), doubleCoverPiece V w'' h i) = halfOpenZonotope V w'' ∧
      Pairwise (Disjoint on doubleCoverPiece V w'' h) :=
  ⟨iUnion_doubleCoverPiece_eq_halfOpenZonotope hh_ne hh_ker,
    pairwise_disjoint_doubleCoverPiece hrank hw hh_ne hh_ker⟩

/-- Pointwise integer support-indicator identity for the half-open zonotope decomposition. -/
theorem sum_supportInd_doubleCoverPiece {k : ℕ} {V : Matrix (Fin k) (Fin (k + 1)) ℝ}
    {w'' : Fin k → ℝ} {h : Fin (k + 1) → ℝ} (hrank : V.rank = k)
    (hw : IsColGeneric V w'') (hh_ne : h ≠ 0) (hh_ker : V *ᵥ h = 0) (p : Fin k → ℝ) :
    (∑ i : Fin (k + 1), supportInd (doubleCoverPiece V w'' h i) p) =
      supportInd (halfOpenZonotope V w'') p := by
  have hunion := iUnion_doubleCoverPiece_eq_halfOpenZonotope (w'' := w'') hh_ne hh_ker
  have hdisj := pairwise_disjoint_doubleCoverPiece hrank hw hh_ne hh_ker
  by_cases hp : p ∈ halfOpenZonotope V w''
  · obtain ⟨i₀, hi₀⟩ : ∃ i, p ∈ doubleCoverPiece V w'' h i := Set.mem_iUnion.mp (hunion ▸ hp)
    rw [supportInd_of_mem hp, Finset.sum_eq_single i₀]
    · exact supportInd_of_mem hi₀
    · exact fun j _ hne ↦ supportInd_of_notMem fun hpj ↦ Set.disjoint_left.mp (hdisj hne) hpj hi₀
    · exact fun hnot ↦ absurd (Finset.mem_univ i₀) hnot
  · rw [supportInd_of_notMem hp]
    refine Finset.sum_eq_zero fun i _ ↦ supportInd_of_notMem fun hpi ↦ hp ?_
    rw [← hunion]
    exact Set.mem_iUnion.mpr ⟨i, hpi⟩

end Papers.arxiv_2307_07900
