module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Patra, Jyoti Rani, Sanjay Kumar
   Mahto, "Spectral properties of the Rhaly operator on weighted null sequence spaces and
   associated operator ideals", arXiv:2305.04624, https://arxiv.org/abs/2305.04624. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.BanachDualSpectrum
public import Papers.arxiv_2305_04624.SpectralAsymptotics
public import Papers.arxiv_2305_04624.WeightedC0Rhaly

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# Explicit Resolvent Matrix and Spectrum Enclosure of the Rhaly Operator on $c_0(s)$

This module formalizes the lower-triangular inverse matrix representation of
$(R_a - \lambda I)^{-1}$ and the unconditional spectrum enclosure Theorem `\ref{resolvant}` for
bounded Rhaly operators on weighted null sequence spaces `SequenceSpace.WeightedC0 s hs ℂ` from
Section 4 of Patra, Rani, and Mahto (`arXiv:2305.04624` / `arXiv:2305.04624v1`) under standard
Lean axioms.

## Main declarations

* **Explicit lower-triangular inverse matrix**: `rhalyResolventMatrix`,
  `rhalyResolventMatrix_def`, `rhalyResolventMatrix_apply_diag`,
  `rhalyResolventMatrix_apply_lt`, `rhalyResolventMatrix_apply_gt`,
  `rhalyResolventMatrix_isLowerTriangular`.
* **Algebraic inverse and exact resolvent criteria**: `injective_rhalyOp_sub_smul`,
  `notMem_spectrum_rhalyOp_of_memMatrixClass_resolvent`,
  `exists_resolvent_row_bound_of_notMem_spectrum`,
  `notMem_spectrum_rhalyOp_iff_memMatrixClass_resolvent`.
* **Spectrum lower and upper enclosures**: `range_subset_pointSpectrum_precomp_rhalyOp`,
  `closure_range_subset_spectrum_rhalyOp`, `closure_range_ofReal_eq_union_zero`,
  `spectrum_rhalyOp_subset`, `spectrum_rhalyOp_subset_closedDisk_union`.

## Source correspondence

* `Manuscript.tex:597-612` and `Manuscript.tex:757` (`\label{main_spectrum}`
  part (iv)): `closure_range_subset_spectrum_rhalyOp`, `spectrum_rhalyOp_subset`,
  `spectrum_rhalyOp_subset_closedDisk_union`.
* `Manuscript.tex:633-640`: `rhalyResolventMatrix`,
  `notMem_spectrum_rhalyOp_of_memMatrixClass_resolvent`,
  `exists_resolvent_row_bound_of_notMem_spectrum`,
  `notMem_spectrum_rhalyOp_iff_memMatrixClass_resolvent`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2305_04624

public section

open Filter Topology SequenceSpace
open scoped BigOperators

/-! ### Section 1: Explicit Lower-Triangular Inverse Matrix -/

section ResolventMatrix

/-- Explicit lower-triangular candidate inverse matrix `(b_{n,k})` for `R_a - λ I`
(`Manuscript.tex:634-638`, 0-indexed): `(a_n - λ)⁻¹` on the diagonal `n = k`,
`-a_n / (λ^2 * ∏_{j = k}^n (1 - a_j / λ))` strictly below the diagonal `k < n`, and `0` strictly
above the diagonal `n < k`. -/
noncomputable def rhalyResolventMatrix (a : ℕ → ℂ) (lam : ℂ) : ℕ → ℕ → ℂ :=
  fun n k ↦
    if n = k then (a n - lam)⁻¹
    else if k < n then -a n / (lam ^ 2 * ∏ j ∈ Finset.Icc k n, (1 - a j / lam))
    else 0

/-- Definitional unfolding of `rhalyResolventMatrix`. -/
theorem rhalyResolventMatrix_def (a : ℕ → ℂ) (lam : ℂ) :
    rhalyResolventMatrix a lam = fun n k ↦
      if n = k then (a n - lam)⁻¹
      else if k < n then -a n / (lam ^ 2 * ∏ j ∈ Finset.Icc k n, (1 - a j / lam))
      else 0 := (rfl)

/-- Diagonal entries of `rhalyResolventMatrix`: `b_{n,n} = (a_n - λ)⁻¹`. -/
@[simp]
theorem rhalyResolventMatrix_apply_diag (a : ℕ → ℂ) (lam : ℂ) (n : ℕ) :
    rhalyResolventMatrix a lam n n = (a n - lam)⁻¹ := by
  simp [rhalyResolventMatrix_def]

/-- Strictly subdiagonal entries (`k < n`) of `rhalyResolventMatrix`. -/
@[simp]
theorem rhalyResolventMatrix_apply_lt (a : ℕ → ℂ) (lam : ℂ) {n k : ℕ} (hkn : k < n) :
    rhalyResolventMatrix a lam n k =
      -a n / (lam ^ 2 * ∏ j ∈ Finset.Icc k n, (1 - a j / lam)) := by
  rw [rhalyResolventMatrix_def]; dsimp only; rw [ite_eq_right hkn.ne', ite_eq_left hkn]

/-- Strictly superdiagonal entries (`n < k`) of `rhalyResolventMatrix` vanish. -/
@[simp]
theorem rhalyResolventMatrix_apply_gt (a : ℕ → ℂ) (lam : ℂ) {n k : ℕ} (hnk : n < k) :
    rhalyResolventMatrix a lam n k = 0 := by
  rw [rhalyResolventMatrix_def]; dsimp only
  rw [ite_eq_right hnk.ne, ite_eq_right (not_lt_of_gt hnk)]

/-- Every `rhalyResolventMatrix a lam` is lower triangular. -/
theorem rhalyResolventMatrix_isLowerTriangular (a : ℕ → ℂ) (lam : ℂ) :
    IsLowerTriangularMatrix (rhalyResolventMatrix a lam) := by
  rw [isLowerTriangularMatrix_def]; exact fun _ _ hnk ↦ rhalyResolventMatrix_apply_gt a lam hnk

private lemma rhalyResolvent_row_summable (s : ℕ → ℝ) (a : ℕ → ℂ) (lam : ℂ) (n : ℕ) :
    Summable fun k ↦ s n * ‖rhalyResolventMatrix a lam n k‖ / s k :=
  summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ by
    rw [rhalyResolventMatrix_apply_gt a lam (not_lt.mp (Finset.mem_range.not.mp hk)),
      norm_zero, mul_zero, zero_div]

private lemma rhalyResolvent_row_tsum (s : ℕ → ℝ) (a : ℕ → ℂ) (lam : ℂ) (n : ℕ) :
    ∑' k : ℕ, s n * ‖rhalyResolventMatrix a lam n k‖ / s k =
      ∑ k ∈ Finset.range (n + 1), s n * ‖rhalyResolventMatrix a lam n k‖ / s k :=
  tsum_eq_sum fun k hk ↦ by
    rw [rhalyResolventMatrix_apply_gt a lam (not_lt.mp (Finset.mem_range.not.mp hk)),
      norm_zero, mul_zero, zero_div]

end ResolventMatrix

/-! ### Section 2: Algebraic Inverse Identities and Exact Resolvent Criterion -/

section ResolventCriterion

private lemma one_sub_div_ne_zero {z lam : ℂ} (hlam : lam ≠ 0) (hne : z ≠ lam) :
    1 - z / lam ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ hne (by simpa [div_mul_cancel₀ z hlam] using (congrArg (· * lam) h).symm)

private lemma prod_one_sub_div_ne_zero {a : ℕ → ℂ} {lam : ℂ} (hlam : lam ≠ 0)
    (havoid : ∀ n, a n ≠ lam) (k n : ℕ) :
    ∏ j ∈ Finset.Icc k n, (1 - a j / lam) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ ↦ one_sub_div_ne_zero hlam (havoid j)

private lemma sum_Icc_rhalyResolventMatrix {a : ℕ → ℂ} {lam : ℂ} (hlam : lam ≠ 0)
    (havoid : ∀ n, a n ≠ lam) {k n : ℕ} (hkn : k ≤ n) :
    ∑ m ∈ Finset.Icc k n, rhalyResolventMatrix a lam m k =
      -(lam * ∏ j ∈ Finset.Icc k n, (1 - a j / lam))⁻¹ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  induction d with
  | zero =>
    simp only [add_zero, Finset.Icc_self, Finset.sum_singleton, Finset.prod_singleton,
      rhalyResolventMatrix_apply_diag]
    have hid : lam * (1 - a k / lam) = -(a k - lam) := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hlam]; ring
    rw [hid, inv_neg, neg_neg]
  | succ d ih =>
    have hIcc : Finset.Icc k (k + d + 1) = insert (k + d + 1) (Finset.Icc k (k + d)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot_mem : k + d + 1 ∉ Finset.Icc k (k + d) := by simp
    rw [show k + (d + 1) = k + d + 1 by omega, hIcc, Finset.sum_insert hnot_mem,
      ih (Nat.le_add_right k d), ← hIcc, rhalyResolventMatrix_apply_lt a lam (by omega),
      hIcc, Finset.prod_insert hnot_mem]
    set P := ∏ j ∈ Finset.Icc k (k + d), (1 - a j / lam)
    set q := 1 - a (k + d + 1) / lam
    have hP : P ≠ 0 := prod_one_sub_div_ne_zero hlam havoid k (k + d)
    have hq : q ≠ 0 := one_sub_div_ne_zero hlam (havoid (k + d + 1))
    have ha_eq : a (k + d + 1) = lam * (1 - q) := by
      dsimp only [q]; rw [sub_sub_cancel, mul_div_cancel₀ _ hlam]
    rw [ha_eq]; field_simp [hlam, hP, hq]; ring

private lemma rhaly_col_resolvent_identity {a : ℕ → ℂ} {lam : ℂ} (hlam : lam ≠ 0)
    (havoid : ∀ n, a n ≠ lam) (n k : ℕ) :
    a n * (∑ m ∈ Finset.range (n + 1), rhalyResolventMatrix a lam m k) -
        lam * rhalyResolventMatrix a lam n k =
      if n = k then 1 else 0 := by
  rcases lt_trichotomy n k with hnk | rfl | hkn
  · rw [ite_eq_right hnk.ne, rhalyResolventMatrix_apply_gt a lam hnk, mul_zero, sub_zero,
      Finset.sum_eq_zero fun m hm ↦ rhalyResolventMatrix_apply_gt a lam
        (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hnk), mul_zero]
  · rw [ite_eq_left rfl, rhalyResolventMatrix_apply_diag]
    have hsum : ∑ m ∈ Finset.range (n + 1), rhalyResolventMatrix a lam m n = (a n - lam)⁻¹ := by
      rw [Finset.sum_eq_single n]
      · exact rhalyResolventMatrix_apply_diag a lam n
      · exact fun m hm hmn ↦ rhalyResolventMatrix_apply_gt a lam
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hmn)
      · exact fun hn ↦ (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim
    rw [hsum, ← sub_mul, mul_inv_cancel₀ (sub_ne_zero.mpr (havoid n))]
  · rw [ite_eq_right hkn.ne']
    have hsub_sum : ∑ m ∈ Finset.range (n + 1), rhalyResolventMatrix a lam m k =
        ∑ m ∈ Finset.Icc k n, rhalyResolventMatrix a lam m k := by
      refine (Finset.sum_subset (fun m hm ↦ ?_) fun m hm hnot ↦ ?_).symm
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)
      · have hmk : m < k := by simp only [Finset.mem_range, Finset.mem_Icc] at hm hnot; omega
        exact rhalyResolventMatrix_apply_gt a lam hmk
    rw [hsub_sum, sum_Icc_rhalyResolventMatrix hlam havoid hkn.le,
      rhalyResolventMatrix_apply_lt a lam hkn]
    have hP : ∏ j ∈ Finset.Icc k n, (1 - a j / lam) ≠ 0 :=
      prod_one_sub_div_ne_zero hlam havoid k n
    field_simp [hlam, hP]; ring

private lemma eq_zero_of_rhaly_sub_smul_rec {a d : ℕ → ℂ} {lam : ℂ}
    (havoid : ∀ n, a n ≠ lam)
    (hrec : ∀ n : ℕ, a n * (∑ k ∈ Finset.range (n + 1), d k) - lam * d n = 0) :
    ∀ n : ℕ, d n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hn := hrec n
    rw [Finset.sum_range_succ,
      Finset.sum_eq_zero (fun k hk ↦ ih k (Finset.mem_range.mp hk)), zero_add] at hn
    exact (mul_eq_zero.mp (by linear_combination hn : (a n - lam) * d n = 0)).resolve_left
      (sub_ne_zero.mpr (havoid n))

/-- Whenever `lam` avoids every diagonal entry `a n`, the shifted Rhaly operator
`rhalyOp s s hs hs hA - lam • 1` is injective on `WeightedC0 s hs ℂ`. -/
theorem injective_rhalyOp_sub_smul {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) {a : ℕ → ℂ}
    (hA : MemMatrixClass (rhalyMatrix a)
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs)))
    {lam : ℂ} (havoid : ∀ n, a n ≠ lam) :
    Function.Injective
      (rhalyOp s s hs hs hA - lam • (1 : WeightedC0 s hs ℂ →L[ℂ] WeightedC0 s hs ℂ)) := by
  intro x y hxy
  let z : WeightedC0 s hs ℂ := x - y
  have hsub :
      (rhalyOp s s hs hs hA - lam • (1 : WeightedC0 s hs ℂ →L[ℂ] WeightedC0 s hs ℂ)) z = 0 := by
    dsimp only [z]; rw [map_sub, hxy, sub_self]
  refine sub_eq_zero.mp (WeightedC0.ext (eq_zero_of_rhaly_sub_smul_rec (d := ⇑z) havoid fun n ↦ ?_))
  have hn := congrArg (fun f : WeightedC0 s hs ℂ ↦ f n) hsub
  simpa [sub_apply, smul_apply, one_apply_eq_self, WeightedC0.sub_apply, WeightedC0.smul_apply,
    WeightedC0.zero_apply, smul_eq_mul] using hn

/-- Sufficiency of `MemMatrixClass (rhalyResolventMatrix a lam)` for `lam` to lie in the resolvent
set of `rhalyOp s s hs hs hA` (`Manuscript.tex:633-640`). -/
theorem notMem_spectrum_rhalyOp_of_memMatrixClass_resolvent {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    {a : ℕ → ℂ}
    (hA : MemMatrixClass (rhalyMatrix a)
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs)))
    {lam : ℂ} (hlam : lam ≠ 0) (havoid : ∀ n, a n ≠ lam)
    (hB : MemMatrixClass (rhalyResolventMatrix a lam)
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs))) :
    lam ∉ spectrum ℂ (rhalyOp s s hs hs hA) := by
  let L : WeightedC0 s hs ℂ →L[ℂ] WeightedC0 s hs ℂ :=
    rhalyOp s s hs hs hA - lam • (1 : WeightedC0 s hs ℂ →L[ℂ] WeightedC0 s hs ℂ)
  let B : WeightedC0 s hs ℂ →L[ℂ] WeightedC0 s hs ℂ :=
    matrixTransformCLM (isBKSpace_weightedC0 ℂ hs) (isBKSpace_weightedC0 ℂ hs) hB
  have hB_apply (x : WeightedC0 s hs ℂ) (m : ℕ) :
      B x m = ∑ k ∈ Finset.range (m + 1), rhalyResolventMatrix a lam m k * x k := by
    rw [← weightedC0ToSeqLM_apply ℂ hs, matrixTransformCLM_apply,
      (rhalyResolventMatrix_isLowerTriangular a lam).matrixTransform_apply]
    simp_rw [weightedC0ToSeqLM_apply]
  have hLB : L * B = 1 := by
    ext x n
    change L (B x) n = x n
    simp only [L, sub_apply, smul_apply, one_apply_eq_self, WeightedC0.sub_apply,
      WeightedC0.smul_apply, smul_eq_mul, rhalyOp_apply]
    have hsum_ext : ∑ m ∈ Finset.range (n + 1), B x m =
        ∑ k ∈ Finset.range (n + 1),
          (∑ m ∈ Finset.range (n + 1), rhalyResolventMatrix a lam m k) * x k := by
      calc ∑ m ∈ Finset.range (n + 1), B x m
          = ∑ m ∈ Finset.range (n + 1),
              ∑ k ∈ Finset.range (n + 1), rhalyResolventMatrix a lam m k * x k := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            rw [hB_apply]
            refine Finset.sum_subset (Finset.range_mono ?_) fun k _ hk ↦ ?_
            · exact Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
            · rw [rhalyResolventMatrix_apply_gt a lam (not_lt.mp (Finset.mem_range.not.mp hk)),
                zero_mul]
        _ = ∑ k ∈ Finset.range (n + 1),
              ∑ m ∈ Finset.range (n + 1), rhalyResolventMatrix a lam m k * x k := Finset.sum_comm
        _ = ∑ k ∈ Finset.range (n + 1),
              (∑ m ∈ Finset.range (n + 1), rhalyResolventMatrix a lam m k) * x k :=
            Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    rw [hsum_ext, hB_apply x n, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∑ k ∈ Finset.range (n + 1),
        (a n * ((∑ m ∈ Finset.range (n + 1), rhalyResolventMatrix a lam m k) * x k) -
          lam * (rhalyResolventMatrix a lam n k * x k)) =
        ∑ k ∈ Finset.range (n + 1), (if n = k then (1 : ℂ) else 0) * x k :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [← mul_assoc, ← mul_assoc, ← sub_mul, rhaly_col_resolvent_identity hlam havoid n k]
    rw [hterm, Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; simp [hkn.symm]
    · exact fun hn ↦ (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim
  have hinj : Function.Injective L := injective_rhalyOp_sub_smul hs hA havoid
  have hBL : B * L = 1 := by
    ext x n
    refine congrArg (fun f : WeightedC0 s hs ℂ ↦ f n) (hinj ?_)
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun hLB (L x)
  have hunitL : IsUnit L := ⟨⟨L, B, hLB, hBL⟩, rfl⟩
  rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one]
  simpa only [L, neg_sub] using hunitL.neg

private lemma inv_rhalyOp_apply_single {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) {a : ℕ → ℂ}
    (hA : MemMatrixClass (rhalyMatrix a)
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs)))
    {lam : ℂ} (hlam : lam ≠ 0) (havoid : ∀ n, a n ≠ lam)
    {U : WeightedC0 s hs ℂ →L[ℂ] WeightedC0 s hs ℂ}
    (hLU : (rhalyOp s s hs hs hA - lam • (1 : WeightedC0 s hs ℂ →L[ℂ] WeightedC0 s hs ℂ)) * U = 1)
    (k n : ℕ) :
    U (WeightedC0.single k (1 : ℂ)) n = rhalyResolventMatrix a lam n k := by
  let y : WeightedC0 s hs ℂ := U (WeightedC0.single k (1 : ℂ))
  suffices hd : ∀ m : ℕ, (y m - rhalyResolventMatrix a lam m k) = 0 from sub_eq_zero.mp (hd n)
  refine eq_zero_of_rhaly_sub_smul_rec havoid fun m ↦ ?_
  have hm := congrArg (fun f : WeightedC0 s hs ℂ ↦ f m)
    (DFunLike.congr_fun hLU (WeightedC0.single k (1 : ℂ)))
  change ((rhalyOp s s hs hs hA - lam • 1) y) m =
    (WeightedC0.single (w := s) (hw := hs) k (1 : ℂ)) m at hm
  simp only [sub_apply, smul_apply, one_apply_eq_self, WeightedC0.sub_apply,
    WeightedC0.smul_apply, smul_eq_mul, rhalyOp_apply] at hm
  have hsingle :
      (WeightedC0.single (w := s) (hw := hs) k (1 : ℂ)) m = if m = k then 1 else 0 := by
    by_cases hmk : m = k
    · subst hmk; simp
    · simp [WeightedC0.single_apply_ne k (1 : ℂ) hmk, hmk]
  have hcol := rhaly_col_resolvent_identity hlam havoid m k
  rw [Finset.sum_sub_distrib, mul_sub, mul_sub]
  linear_combination hm + hsingle - hcol

/-- Necessity of bounded weighted row sums of `rhalyResolventMatrix a lam` when `lam` lies in the
resolvent set of `rhalyOp s s hs hs hA` (`Manuscript.tex:633-640`). -/
theorem exists_resolvent_row_bound_of_notMem_spectrum {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    {a : ℕ → ℂ}
    (hA : MemMatrixClass (rhalyMatrix a)
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs)))
    {lam : ℂ} (hlam : lam ≠ 0) (havoid : ∀ n, a n ≠ lam)
    (hnot : lam ∉ spectrum ℂ (rhalyOp s s hs hs hA)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ,
      s n * (∑ k ∈ Finset.range (n + 1), ‖rhalyResolventMatrix a lam n k‖ / s k) ≤ M := by
  rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at hnot
  obtain ⟨u, hu⟩ : IsUnit
      (rhalyOp s s hs hs hA - lam • (1 : WeightedC0 s hs ℂ →L[ℂ] WeightedC0 s hs ℂ)) := by
    simpa only [neg_sub] using hnot.neg
  let U : WeightedC0 s hs ℂ →L[ℂ] WeightedC0 s hs ℂ := ↑u⁻¹
  have hLU : (rhalyOp s s hs hs hA - lam • (1 : WeightedC0 s hs ℂ →L[ℂ] WeightedC0 s hs ℂ)) * U =
      1 := by rw [← hu]; exact u.val_inv
  refine ⟨‖U‖, norm_nonneg U, fun n ↦ ?_⟩
  let c : ℕ → ℂ := fun k ↦ ((s k)⁻¹ : ℂ) *
    (if rhalyResolventMatrix a lam n k = 0 then 0
     else (‖rhalyResolventMatrix a lam n k‖ : ℂ) / rhalyResolventMatrix a lam n k)
  let v : WeightedC0 s hs ℂ := ∑ k ∈ Finset.range (n + 1), c k • WeightedC0.single k (1 : ℂ)
  have hv_norm : ‖v‖ ≤ 1 := by
    refine WeightedC0.norm_le_of_forall_mul_le v zero_le_one fun j ↦ ?_
    have hv_apply : v j = if j ∈ Finset.range (n + 1) then c j else 0 := by
      simp only [v, WeightedC0.sum_apply, WeightedC0.smul_apply, smul_eq_mul]
      by_cases hj : j ∈ Finset.range (n + 1)
      · rw [ite_eq_left hj, Finset.sum_eq_single j]
        · rw [WeightedC0.single_apply_self, mul_one]
        · intro k _ hkj; rw [WeightedC0.single_apply_ne k (1 : ℂ) hkj.symm, mul_zero]
        · exact fun hj' ↦ (hj' hj).elim
      · rw [ite_eq_right hj]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [WeightedC0.single_apply_ne k (1 : ℂ) (fun h : j = k ↦ hj (by rwa [h])), mul_zero]
    rw [hv_apply]
    split_ifs with hj
    · dsimp only [c]
      split_ifs with hz
      · simp
      · rw [norm_mul, norm_div, norm_inv, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (hs j).le, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hz), mul_one, mul_inv_cancel₀ (hs j).ne']
    · simp
  have hUv : U v n =
      (((∑ k ∈ Finset.range (n + 1), ‖rhalyResolventMatrix a lam n k‖ / s k : ℝ)) : ℂ) := by
    simp only [v, map_sum, map_smul, WeightedC0.sum_apply, WeightedC0.smul_apply, smul_eq_mul,
      inv_rhalyOp_apply_single hs hA hlam havoid hLU, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [c]; split_ifs with hz
    · simp [hz]
    · rw [mul_assoc, div_mul_cancel₀ _ hz, div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv]
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (n + 1), ‖rhalyResolventMatrix a lam n k‖ / s k :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (norm_nonneg _) (hs k).le
  have hcoord := WeightedC0.norm_mul_apply_le_norm (U v) n
  rw [hUv, Complex.norm_real, Real.norm_of_nonneg hsum_nn] at hcoord
  exact hcoord.trans ((U.le_opNorm v).trans
    ((mul_le_mul_of_nonneg_left hv_norm (norm_nonneg U)).trans_eq (mul_one _)))

/-- Exact matrix-class characterization of the resolvent set away from `0` and `{a_n}`
(`Manuscript.tex:633-640`): `lam ∉ spectrum ℂ (rhalyOp s s hs hs hA)` if and only if
`rhalyResolventMatrix a lam` maps `WeightedC0 s hs ℂ` into `WeightedC0 s hs ℂ`. -/
theorem notMem_spectrum_rhalyOp_iff_memMatrixClass_resolvent {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    {a : ℕ → ℂ}
    (hA : MemMatrixClass (rhalyMatrix a)
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs)))
    {lam : ℂ} (hlam : lam ≠ 0) (havoid : ∀ n, a n ≠ lam) :
    lam ∉ spectrum ℂ (rhalyOp s s hs hs hA) ↔
      MemMatrixClass (rhalyResolventMatrix a lam)
        (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs)) := by
  refine ⟨fun hnot ↦ ?_, notMem_spectrum_rhalyOp_of_memMatrixClass_resolvent hs hA hlam havoid⟩
  obtain ⟨M, _, hM⟩ := exists_resolvent_row_bound_of_notMem_spectrum hs hA hlam havoid hnot
  rw [memMatrixClass_weightedC0_weightedC0_iff hs hs, hasBoundedWeightedRowL1_def]
  refine ⟨⟨rhalyResolvent_row_summable s a lam, M, fun n ↦ ?_⟩, fun k ↦ ?_⟩
  · rw [rhalyResolvent_row_tsum]; simpa only [Finset.mul_sum, mul_div_assoc] using hM n
  · rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at hnot
    obtain ⟨u, hu⟩ : IsUnit
        (rhalyOp s s hs hs hA - lam • (1 : WeightedC0 s hs ℂ →L[ℂ] WeightedC0 s hs ℂ)) := by
      simpa only [neg_sub] using hnot.neg
    let U : WeightedC0 s hs ℂ →L[ℂ] WeightedC0 s hs ℂ := ↑u⁻¹
    have hLU :
        (rhalyOp s s hs hs hA - lam • (1 : WeightedC0 s hs ℂ →L[ℂ] WeightedC0 s hs ℂ)) * U = 1 := by
      rw [← hu]; exact u.val_inv
    have htend := (U (WeightedC0.single k (1 : ℂ))).tendsto_mul_norm
    rw [Nat.cofinite_eq_atTop] at htend
    exact htend.congr fun n ↦ by rw [inv_rhalyOp_apply_single hs hA hlam havoid hLU k n]

end ResolventCriterion

/-! ### Section 3: Unconditional Spectrum Enclosures -/

section SpectrumEnclosure

/-- Every nonzero diagonal entry `a_l` belongs to the point spectrum of the Banach transpose
`precomp ℂ (rhalyOp s s hs hs hA)` (`Manuscript.tex:509, 632`). -/
theorem range_subset_pointSpectrum_precomp_rhalyOp {a : ℕ → ℂ} (ha_ne : ∀ n, a n ≠ 0)
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (hA : MemMatrixClass (rhalyMatrix a)
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs))) :
    Set.range a ⊆
      ContinuousLinearMap.pointSpectrum ℂ
        (ContinuousLinearMap.precomp ℂ (rhalyOp s s hs hs hA) :
          StrongDual ℂ (WeightedC0 s hs ℂ) →L[ℂ] StrongDual ℂ (WeightedC0 s hs ℂ)) := by
  rintro _ ⟨l, rfl⟩
  let x : ℕ → ℂ := fun m ↦ ∏ j ∈ Finset.range m, (1 - a j / a l)
  have hx_zero : ∀ m, l + 1 ≤ m → x m = 0 := fun m hm ↦
    Finset.prod_eq_zero (i := l) (Finset.mem_range.mpr (by omega)) (by simp [div_self (ha_ne l)])
  have hx_sum : Summable fun k ↦ (s k)⁻¹ * ‖x k‖ :=
    summable_of_ne_finset_zero (s := Finset.range (l + 1)) fun k hk ↦ by
      rw [hx_zero k (not_lt.mp (Finset.mem_range.not.mp hk)), norm_zero, mul_zero]
  have hx_lim : Tendsto x atTop (𝓝 0) :=
    tendsto_atTop_of_eventually_const fun m hm ↦ hx_zero m hm
  have hrec (k : ℕ) : a k * x k = a l * (x k - x (k + 1)) := by
    rw [show x (k + 1) = x k * (1 - a k / a l) from Finset.prod_range_succ _ k]
    have hal : a l ≠ 0 := ha_ne l
    field_simp [hal]; ring
  let φ : StrongDual ℂ (WeightedC0 s hs ℂ) :=
    WeightedC0.dualEquiv hs (WeightedLp.ofSummableOne (hw := WeightedC0.invPos hs) x hx_sum)
  obtain ⟨hφ_eig, hφ0⟩ := rhalyTransposeAction_eq_of_recurrence hs hA hx_sum hx_lim hrec
  rw [ContinuousLinearMap.mem_pointSpectrum_iff, Submodule.ne_bot_iff]
  refine ⟨φ, ?_, ?_⟩
  · rw [LinearMap.mem_ker]
    change ContinuousLinearMap.precomp ℂ (rhalyOp s s hs hs hA) φ - a l • φ = 0
    exact sub_eq_zero.mpr hφ_eig
  · intro h0
    have h0' : φ (WeightedC0.single 0 (1 : ℂ)) = x 0 := hφ0
    rw [h0, zero_apply, show x 0 = 1 from Finset.prod_range_zero _] at h0'
    exact one_ne_zero h0'.symm

/-- Unconditional lower inclusion `closure (Set.range a) ⊆ spectrum ℂ (rhalyOp s s hs hs hA)` for
any strictly positive sequence `a` and strictly positive weight `s` (`Manuscript.tex:632`). -/
theorem closure_range_subset_spectrum_rhalyOp {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs))) :
    closure (Set.range fun n : ℕ ↦ (a n : ℂ)) ⊆ spectrum ℂ (rhalyOp s s hs hs hA) :=
  closure_minimal
    ((range_subset_pointSpectrum_precomp_rhalyOp
      (fun n ↦ Complex.ofReal_ne_zero.mpr (ha_pos n).ne') hs hA).trans
      (ContinuousLinearMap.pointSpectrum_precomp_subset_spectrum (rhalyOp s s hs hs hA)))
    (spectrum.isClosed (rhalyOp s s hs hs hA))

/-- For any real sequence `a` converging to `0`, the closure in `ℂ` of
`Set.range (fun n ↦ (a n : ℂ))` is `Set.range (fun n ↦ (a n : ℂ)) ∪ {0}`. -/
theorem closure_range_ofReal_eq_union_zero {a : ℕ → ℝ} (ha0 : Tendsto a atTop (𝓝 0)) :
    closure (Set.range fun n : ℕ ↦ (a n : ℂ)) =
      (Set.range fun n : ℕ ↦ (a n : ℂ)) ∪ {0} := by
  have hu0 : Tendsto (fun n : ℕ ↦ (a n : ℂ)) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp ha0
    rwa [Complex.ofReal_zero] at h
  rw [Set.union_comm, Set.singleton_union]
  exact Set.Subset.antisymm
    (closure_minimal (Set.subset_insert 0 _) hu0.isCompact_insert_range.isClosed)
    (Set.insert_subset (mem_closure_of_tendsto hu0 (Eventually.of_forall fun n ↦ ⟨n, rfl⟩))
      subset_closure)

private lemma rpow_neg_le_sub_rpow {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (k : ℕ) :
    ((k : ℝ) + 1) ^ (-δ) ≤ (1 - δ)⁻¹ * (((k : ℝ) + 1) ^ (1 - δ) - (k : ℝ) ^ (1 - δ)) := by
  have h1δ : 0 < 1 - δ := by linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [Nat.cast_zero, zero_add, Real.one_rpow, Real.zero_rpow h1δ.ne', sub_zero, mul_one]
    exact (one_le_inv₀ h1δ).mpr (by linarith)
  · have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hamgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - δ) (w₂ := δ)
      (p₁ := (k : ℝ) / ((k : ℝ) + 1)) (p₂ := 1) h1δ.le hδ0.le (div_nonneg hk0.le hk1.le)
      zero_le_one (sub_add_cancel 1 δ)
    rw [Real.one_rpow, mul_one, Real.div_rpow hk0.le hk1.le,
      show (1 - δ) * ((k : ℝ) / ((k : ℝ) + 1)) + δ * 1 = 1 - (1 - δ) / ((k : ℝ) + 1) by
        field_simp [hk1.ne']; ring] at hamgm
    have hmul := (div_le_iff₀ (Real.rpow_pos_of_pos hk1 (1 - δ))).mp hamgm
    have hsub_pow : ((k : ℝ) + 1) ^ (1 - δ) / ((k : ℝ) + 1) = ((k : ℝ) + 1) ^ (-δ) := by
      calc ((k : ℝ) + 1) ^ (1 - δ) / ((k : ℝ) + 1)
          = ((k : ℝ) + 1) ^ (1 - δ) / ((k : ℝ) + 1) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ((k : ℝ) + 1) ^ ((1 - δ) - 1) := (Real.rpow_sub hk1 (1 - δ) 1).symm
        _ = ((k : ℝ) + 1) ^ (-δ) := by congr 1; ring
    rw [sub_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc, hsub_pow] at hmul
    rw [le_inv_mul_iff₀ h1δ]; linarith

private lemma sum_range_rpow_neg_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ (-δ) ≤ (1 - δ)⁻¹ * ((n : ℝ) + 1) ^ (1 - δ) := by
  have h1δ : 0 < 1 - δ := by linarith
  have hsum : ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ (-δ) ≤
      (1 - δ)⁻¹ * ∑ k ∈ Finset.range n, (((k : ℝ) + 1) ^ (1 - δ) - (k : ℝ) ^ (1 - δ)) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ rpow_neg_le_sub_rpow hδ0 hδ1 k
  have htele : ∑ k ∈ Finset.range n, (((k : ℝ) + 1) ^ (1 - δ) - (k : ℝ) ^ (1 - δ)) =
      (n : ℝ) ^ (1 - δ) := by
    simpa [Nat.cast_add, Nat.cast_one, Real.zero_rpow h1δ.ne'] using
      Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ (1 - δ)) n
  rw [htele] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith) h1δ.le) (inv_nonneg.mpr h1δ.le))

private lemma exists_natAddOne_mul_le {a : ℕ → ℝ} {χ : ℝ}
    (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ((n : ℝ) + 1) * a n ≤ B := by
  obtain ⟨M, hM⟩ := (memLInftySeq_def _).mp
    (MemConvergentSeq.memLInftySeq ((memConvergentSeq_def _).mpr ⟨χ, ha_lim⟩))
  refine ⟨max M 1, lt_of_lt_of_le one_pos (le_max_right M 1), fun n ↦ ?_⟩
  have hn : |((n : ℝ) + 1) * a n| ≤ M := by simpa only [Real.norm_eq_abs] using hM ⟨n, rfl⟩
  exact (le_abs_self _).trans (hn.trans (le_max_left M 1))

/-- **Theorem (`resolvant`, `Manuscript.tex:597-612`)**: for any positive real sequence `a` with
`(n + 1) a_n → χ ≠ 0` and any positive antitone weight `s` such that `R_a ∈ B(c₀(s))`,
`spectrum ℂ R_a ⊆ {λ ∈ (closure S)ᶜ | ‖λ - χ / 2‖ ≤ χ / 2} ∪ closure S`, proved unconditionally
without any partial-sum remainder hypothesis on `a`. -/
theorem spectrum_rhalyOp_subset {a : ℕ → ℝ} {χ : ℝ}
    (ha_pos : ∀ n, 0 < a n)
    (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ))
    (hχ : χ ≠ 0)
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hs_anti : Antitone s)
    (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs))) :
    spectrum ℂ (rhalyOp s s hs hs hA) ⊆
      {lam ∈ (closure (Set.range fun n : ℕ ↦ (a n : ℂ)))ᶜ |
        ‖lam - (χ / 2 : ℂ)‖ ≤ χ / 2} ∪
        closure (Set.range fun n : ℕ ↦ (a n : ℂ)) := by
  let S : Set ℂ := Set.range fun n : ℕ ↦ (a n : ℂ)
  intro lam hspec
  by_cases hcl : lam ∈ closure S
  · exact Or.inr hcl
  · refine Or.inl ⟨hcl, ?_⟩
    by_contra hnot_le
    have hgt : χ / 2 < ‖lam - (χ / 2 : ℂ)‖ := lt_of_not_ge hnot_le
    have h0_cl : (0 : ℂ) ∈ closure S := by
      rw [closure_range_ofReal_eq_union_zero (tendsto_zero_of_mul_tendsto ha_lim)]
      exact Or.inr rfl
    have hlam : lam ≠ 0 := fun h0 ↦ hcl (h0 ▸ h0_cl)
    have havoid : ∀ n : ℕ, (a n : ℂ) ≠ lam := fun n hn ↦ hcl (subset_closure ⟨n, hn⟩)
    obtain ⟨d, hd_pos, hd⟩ : ∃ d : ℝ, 0 < d ∧ ∀ n : ℕ, d ≤ ‖(a n : ℂ) - lam‖ := by
      obtain ⟨d, hd_pos, hd_ball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl lam hcl
      refine ⟨d, hd_pos, fun n ↦ ?_⟩
      by_contra hlt
      exact hd_ball (by rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_not_ge hlt)
        (subset_closure ⟨n, rfl⟩)
    have hχ_pos : 0 < χ := chi_pos_of_tendsto ha_pos ha_lim hχ
    have hre : (lam⁻¹).re * χ < 1 := by
      calc (lam⁻¹).re * χ < χ⁻¹ * χ := mul_lt_mul_of_pos_right
              ((norm_sub_half_gt_iff_re_inv_lt hlam hχ_pos).mp hgt) hχ_pos
        _ = 1 := inv_mul_cancel₀ hχ_pos.ne'
    let δ : ℝ := max (((lam⁻¹).re * χ + 1) / 2) (1 / 2)
    have hδ0 : 0 < δ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _)
    have hδ1 : δ < 1 := max_lt (by linarith) (by norm_num)
    have hre_δ : (lam⁻¹).re * χ < δ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    obtain ⟨C₁, hC₁_pos, hprod⟩ :=
      prod_inv_le_rpow_of_re_inv_mul_lt ha_lim hlam havoid hre_δ
    obtain ⟨B, hB_pos, hB⟩ := exists_natAddOne_mul_le ha_lim
    let ac : ℕ → ℂ := fun n ↦ (a n : ℂ)
    let K : ℝ := B * ‖lam‖⁻¹ ^ 2 * C₁
    have hK_pos : 0 < K :=
      mul_pos (mul_pos hB_pos (sq_pos_of_pos (inv_pos.mpr (norm_pos_iff.mpr hlam)))) hC₁_pos
    have hentry_lt {n k : ℕ} (hkn : k < n) :
        ‖rhalyResolventMatrix ac lam n k‖ ≤
          K * ((n : ℝ) + 1) ^ (δ - 1) * ((k : ℝ) + 1) ^ (-δ) := by
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have han_le : a n ≤ B * ((n : ℝ) + 1)⁻¹ :=
        (le_mul_inv_iff₀ hn1_pos).mpr (by linarith [hB n])
      rw [rhalyResolventMatrix_apply_lt ac lam hkn, norm_div, norm_neg,
        show ‖ac n‖ = a n by simp [ac, Real.norm_of_nonneg (ha_pos n).le],
        norm_mul, norm_pow, norm_prod, div_eq_mul_inv, mul_inv, ← inv_pow]
      have hratio : (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ δ =
          ((n : ℝ) + 1) ^ δ * ((k : ℝ) + 1) ^ (-δ) := by
        rw [Real.div_rpow hn1_pos.le hk1_pos.le, Real.rpow_neg hk1_pos.le, div_eq_mul_inv]
      have hn_pow : ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1) ^ δ = ((n : ℝ) + 1) ^ (δ - 1) := by
        rw [show δ - 1 = δ + (-1) by ring, Real.rpow_add hn1_pos, Real.rpow_neg_one, mul_comm]
      calc a n * (‖lam‖⁻¹ ^ 2 * (∏ j ∈ Finset.Icc k n, ‖1 - ac j / lam‖)⁻¹)
          ≤ (B * ((n : ℝ) + 1)⁻¹) *
              (‖lam‖⁻¹ ^ 2 * (C₁ * (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ δ)) :=
            mul_le_mul han_le (mul_le_mul_of_nonneg_left (hprod k n hkn.le) (by positivity))
              (by positivity) (by positivity)
        _ = K * (((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1) ^ δ) * ((k : ℝ) + 1) ^ (-δ) := by
            rw [hratio]; dsimp [K]; ring
        _ = K * ((n : ℝ) + 1) ^ (δ - 1) * ((k : ℝ) + 1) ^ (-δ) := by rw [hn_pow]
    have hB_mem : MemMatrixClass (rhalyResolventMatrix ac lam)
        (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs)) := by
      rw [memMatrixClass_weightedC0_weightedC0_iff hs hs, hasBoundedWeightedRowL1_def]
      refine ⟨⟨rhalyResolvent_row_summable s ac lam, K * (1 - δ)⁻¹ + d⁻¹, fun n ↦ ?_⟩, fun k ↦ ?_⟩
      · rw [rhalyResolvent_row_tsum, Finset.sum_range_succ]
        have hdiag : s n * ‖rhalyResolventMatrix ac lam n n‖ / s n ≤ d⁻¹ := by
          rw [mul_div_right_comm, div_self (hs n).ne', one_mul,
            rhalyResolventMatrix_apply_diag, norm_inv]
          exact inv_anti₀ hd_pos (hd n)
        have hle1 : ∑ k ∈ Finset.range n, s n * ‖rhalyResolventMatrix ac lam n k‖ / s k ≤
            ∑ k ∈ Finset.range n, K * ((n : ℝ) + 1) ^ (δ - 1) * ((k : ℝ) + 1) ^ (-δ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkn : k < n := Finset.mem_range.mp hk
          have hs_div : s n / s k ≤ 1 := (div_le_one (hs k)).mpr (hs_anti hkn.le)
          calc s n * ‖rhalyResolventMatrix ac lam n k‖ / s k
              = (s n / s k) * ‖rhalyResolventMatrix ac lam n k‖ := by ring
            _ ≤ 1 * ‖rhalyResolventMatrix ac lam n k‖ :=
                mul_le_mul_of_nonneg_right hs_div (norm_nonneg _)
            _ = ‖rhalyResolventMatrix ac lam n k‖ := one_mul _
            _ ≤ K * ((n : ℝ) + 1) ^ (δ - 1) * ((k : ℝ) + 1) ^ (-δ) := hentry_lt hkn
        have hcancel : ((n : ℝ) + 1) ^ (δ - 1) * ((n : ℝ) + 1) ^ (1 - δ) = 1 := by
          rw [← Real.rpow_add (by positivity), show (δ - 1) + (1 - δ) = 0 by ring, Real.rpow_zero]
        have hoff : ∑ k ∈ Finset.range n, s n * ‖rhalyResolventMatrix ac lam n k‖ / s k ≤
            K * (1 - δ)⁻¹ := by
          calc ∑ k ∈ Finset.range n, s n * ‖rhalyResolventMatrix ac lam n k‖ / s k
              ≤ K * ((n : ℝ) + 1) ^ (δ - 1) * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ (-δ) := by
                rwa [← Finset.mul_sum] at hle1
            _ ≤ K * ((n : ℝ) + 1) ^ (δ - 1) * ((1 - δ)⁻¹ * ((n : ℝ) + 1) ^ (1 - δ)) :=
                mul_le_mul_of_nonneg_left (sum_range_rpow_neg_le hδ0 hδ1 n) (by positivity)
            _ = K * (1 - δ)⁻¹ * (((n : ℝ) + 1) ^ (δ - 1) * ((n : ℝ) + 1) ^ (1 - δ)) := by ring
            _ = K * (1 - δ)⁻¹ := by rw [hcancel, mul_one]
        exact add_le_add hoff hdiag
      · have htend_pow : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (δ - 1)) atTop (𝓝 0) :=
          ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - δ)).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr fun n ↦ by
              dsimp only [Function.comp_apply]; congr 1; ring
        have hconst_lim : Tendsto
            (fun n : ℕ ↦ (s 0 * K * ((k : ℝ) + 1) ^ (-δ)) * ((n : ℝ) + 1) ^ (δ - 1))
            atTop (𝓝 0) := by
          simpa only [mul_zero] using htend_pow.const_mul (s 0 * K * ((k : ℝ) + 1) ^ (-δ))
        refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg (hs n).le (norm_nonneg _))
          ?_ hconst_lim
        filter_upwards [eventually_gt_atTop k] with n hkn
        calc s n * ‖rhalyResolventMatrix ac lam n k‖
            ≤ s 0 * (K * ((n : ℝ) + 1) ^ (δ - 1) * ((k : ℝ) + 1) ^ (-δ)) :=
              mul_le_mul (hs_anti (Nat.zero_le n)) (hentry_lt hkn) (norm_nonneg _) (hs 0).le
          _ = (s 0 * K * ((k : ℝ) + 1) ^ (-δ)) * ((n : ℝ) + 1) ^ (δ - 1) := by ring
    exact notMem_spectrum_rhalyOp_of_memMatrixClass_resolvent hs hA hlam havoid hB_mem hspec

/-- Companion closed-disk union form of Theorem `resolvant`:
`spectrum ℂ R_a ⊆ {λ : ℂ | ‖λ - χ / 2‖ ≤ χ / 2} ∪ Set.range a`, absorbing the accumulation point
`0 ∈ closure (Set.range a)` into the closed disk `‖λ - χ / 2‖ ≤ χ / 2`. -/
theorem spectrum_rhalyOp_subset_closedDisk_union {a : ℕ → ℝ} {χ : ℝ}
    (ha_pos : ∀ n, 0 < a n)
    (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ))
    (hχ : χ ≠ 0)
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hs_anti : Antitone s)
    (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs))) :
    spectrum ℂ (rhalyOp s s hs hs hA) ⊆
      {lam : ℂ | ‖lam - (χ / 2 : ℂ)‖ ≤ χ / 2} ∪ Set.range fun n : ℕ ↦ (a n : ℂ) := by
  intro lam hspec
  rcases spectrum_rhalyOp_subset ha_pos ha_lim hχ hs hs_anti hA hspec with ⟨_, hdisk⟩ | hcl
  · exact Or.inl hdisk
  · rw [closure_range_ofReal_eq_union_zero (tendsto_zero_of_mul_tendsto ha_lim)] at hcl
    rcases hcl with hrange | h0
    · exact Or.inr hrange
    · refine Or.inl ?_
      change ‖lam - (χ / 2 : ℂ)‖ ≤ χ / 2
      rw [Set.mem_singleton_iff.mp h0, zero_sub, norm_neg]
      have hχ_pos : 0 < χ := chi_pos_of_tendsto ha_pos ha_lim hχ
      have hcast : (χ / 2 : ℂ) = (((χ / 2 : ℝ)) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (half_pos hχ_pos).le]

end SpectrumEnclosure

end

end Papers.arxiv_2305_04624
