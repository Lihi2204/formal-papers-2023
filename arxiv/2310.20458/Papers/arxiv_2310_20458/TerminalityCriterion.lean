module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Coates, Alexander M. Kasprzyk, Sara
   Veneziale, "Machine learning detects terminal singularities", arXiv:2310.20458 (v1),
   https://arxiv.org/abs/2310.20458. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_20458.Defs
public import Papers.arxiv_2310_20458.KernelLattice
public import Mathlib.Algebra.Order.Floor.Ring

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Triangulation, Terminality Criterion, Computable Algorithm, and Counterexamples

This module formalizes the triangulation of the fan polytope `P` by the omitted-vertex simplices
`Δ_i` (`i ∈ s_+` or `i ∈ s_-`), the repaired lattice-point criterion for `Δ_i` to be mostly empty,
the resulting computable terminality decision algorithm, and verified counterexamples to the
verbatim statements of Proposition 3 and Algorithm 1 in `arXiv:2310.20458v1`.

## Main declarations

- `affineIndependent_deletedSimplex`, `rayVec_notMem_deletedSimplex`: affine independence of the
  vertices of `Δ_i` and non-containment of the omitted vertex `e_i` in `Δ_i`.
- `fanPolytope_eq_biUnion_deletedSimplex_sPos`, `fanPolytope_eq_biUnion_deletedSimplex_sNeg`,
  `deletedSimplex_inter_of_mem_sPos`, `deletedSimplex_inter_of_mem_sNeg`,
  `isMostlyEmptyPolytope_iff_forall_sPos`, `isMostlyEmptyPolytope_iff_forall_sNeg`:
  the two triangulations of `P` indexed by `s_+` and `s_-` and the reduction of `P` being mostly
  empty to each `Δ_i` being mostly empty.
- `colGcd`, `alphaEntry`, `alphaSum`, `betaEntry`, `betaSum`, `fSigned`, `fAbs`,
  `sl2_transform_matrix`: integer parameters and `SL_2(ℤ)` barycentric relations.
- `testCoord`, `isMostlyEmptySimplex_iff_criterion`,
  `isMostlyEmptySimplex_iff_verbatim_of_origin_mem`: repaired fractional-part criterion and its
  specialization to the verbatim form when `i ∈ s_-` and `0 ∈ Δ_i`.
- `testSimplex`, `chooseSide`, `testTerminality`,
  `testTerminality_eq_true_iff_isMostlyEmptyPolytope`: computable decision procedure proved
  equivalent to `IsMostlyEmptyPolytope M`.
- `VerbatimProp3Criterion`, `VerbatimAlgorithm1`, counterexamples `W_err1`/`M_err1` and
  `W_err2`/`M_err2`, and positive witness `W_p2p2`/`M_p2p2` (`ℙ² × ℙ²`).

## Source correspondence

Formalizes Section 5 (`\label{sec:algorithm}`, Proposition 3, Algorithm 1, lines 278–334) and
Appendix E (`\label{sec:proof}`, lines 784–839) of `main.tex`
(`arXiv:2310.20458v1`).

## Formalization Notes

Two discrepancies in `arXiv:2310.20458v1` Proposition 3 / Algorithm 1 are formalized with
verified counterexamples on standard-form admissible weight matrices:
1. `f_i` can be negative when `i ∈ s_+` (`W_err1`), making `{0, ..., f_i - 1}` empty in the
   verbatim range; replacing `f_i` by `|f_i|` fixes the range.
2. Wrapping `α_i^j / α_i` in fractional part `{·}` on the RHS causes false positives whenever
   `0 ∉ Δ_i`, even with all `f_i > 0` on the chosen side `s_-` (`W_err2`), causing verbatim
   Algorithm 1 to return true on a non-terminal polytope; removing `{·}` on the RHS yields the
   exact criterion proved in `isMostlyEmptySimplex_iff_criterion`.
-/

public section

namespace Papers.arxiv_2310_20458

open Matrix

/-! ### 1. Triangulation of the fan polytope by omitted-vertex simplices -/

section Triangulation

variable {N : ℕ}

private theorem rayVec_eq_intCastMap (M : Matrix (Fin N) (Fin (N - 2)) ℤ) (j : Fin N) :
    rayVec M j = intCastMap (N - 2) (M j) := by
  ext c; simp

private theorem rayVec_eq_fun (M : Matrix (Fin N) (Fin (N - 2)) ℤ) (j : Fin N) :
    rayVec M j = fun c ↦ (M j c : ℝ) := by
  ext c; simp

private theorem mem_convexHull_image_rayVec_iff (M : Matrix (Fin N) (Fin (N - 2)) ℤ)
    (S : Set (Fin N)) (x : Fin (N - 2) → ℝ) :
    x ∈ convexHull ℝ (rayVec M '' S) ↔
      ∃ w : Fin N → ℝ, (∀ j, 0 ≤ w j) ∧ (∀ j, j ∉ S → w j = 0) ∧
        (∑ j : Fin N, w j = 1) ∧ ∑ j : Fin N, w j • rayVec M j = x := by
  classical
  constructor
  · intro hx
    let T : Set (Fin (N - 2) → ℝ) :=
      {y | ∃ w : Fin N → ℝ, (∀ j, 0 ≤ w j) ∧ (∀ j, j ∉ S → w j = 0) ∧
        (∑ j : Fin N, w j = 1) ∧ ∑ j : Fin N, w j • rayVec M j = y}
    have hsub : rayVec M '' S ⊆ T := by
      rintro _ ⟨j₀, hj₀, rfl⟩
      refine ⟨fun j ↦ if j = j₀ then 1 else 0, fun j ↦ ?_, fun j hj ↦ ?_, by simp, by simp⟩
      · dsimp only; split_ifs <;> norm_num
      · simp [show j ≠ j₀ from fun h ↦ hj (h ▸ hj₀)]
    have hconv : Convex ℝ T := by
      rintro y₁ ⟨w₁, hw₁0, hw₁s, hw₁1, rfl⟩ y₂ ⟨w₂, hw₂0, hw₂s, hw₂1, rfl⟩ a b ha hb hab
      refine ⟨fun j ↦ a * w₁ j + b * w₂ j,
        fun j ↦ add_nonneg (mul_nonneg ha (hw₁0 j)) (mul_nonneg hb (hw₂0 j)),
        fun j hj ↦ by simp [hw₁s j hj, hw₂s j hj],
        by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁1, hw₂1, mul_one, hab],
        by simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]⟩
    exact convexHull_min hsub hconv hx
  · rintro ⟨w, hw0, hws, hw1, rfl⟩
    let t : Finset (Fin N) := Finset.univ.filter fun j ↦ j ∈ S
    have hsum1 : ∑ j ∈ t, w j = 1 := by
      rw [← hw1]
      exact Finset.sum_subset (Finset.subset_univ t) fun j _ hj ↦ hws j (by simpa [t] using hj)
    have hsumx : ∑ j ∈ t, w j • rayVec M j = ∑ j : Fin N, w j • rayVec M j :=
      Finset.sum_subset (Finset.subset_univ t) fun j _ hj ↦ by
        rw [hws j (by simpa [t] using hj), zero_smul]
    rw [← hsumx]
    exact (convex_convexHull ℝ (rayVec M '' S)).sum_mem (fun j _ ↦ hw0 j) hsum1 fun j hj ↦
      subset_convexHull ℝ _ ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩

private theorem mem_fanPolytope_iff (M : Matrix (Fin N) (Fin (N - 2)) ℤ)
    (x : Fin (N - 2) → ℝ) :
    x ∈ fanPolytope M ↔
      ∃ w : Fin N → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j : Fin N, w j = 1) ∧
        ∑ j : Fin N, w j • rayVec M j = x := by
  rw [fanPolytope_def, ← Set.image_univ, mem_convexHull_image_rayVec_iff]
  simp

private theorem mem_deletedSimplex_iff (M : Matrix (Fin N) (Fin (N - 2)) ℤ) (i : Fin N)
    (x : Fin (N - 2) → ℝ) :
    x ∈ deletedSimplex M i ↔
      ∃ w : Fin N → ℝ, (∀ j, 0 ≤ w j) ∧ w i = 0 ∧ (∑ j : Fin N, w j = 1) ∧
        ∑ j : Fin N, w j • rayVec M j = x := by
  rw [deletedSimplex_def, mem_convexHull_image_rayVec_iff]
  exact ⟨fun ⟨w, h0, hs, h1, hx⟩ ↦ ⟨w, h0, hs i (by simp), h1, hx⟩,
    fun ⟨w, h0, hi, h1, hx⟩ ↦ ⟨w, h0, fun j hj ↦ (show j = i by simpa using hj) ▸ hi, h1, hx⟩⟩

private theorem sum_detColSum_smul_rayVec {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M) :
    ∑ j : Fin N, (detColSum W j : ℝ) • rayVec M j = 0 := by
  simp_rw [rayVec_eq_fun]
  exact (hM.sum_smul_row_eq_zero_iff (R := ℝ) hW.isStandardWeight _).mpr
    ⟨(sumB W : ℝ), -(sumA W : ℝ), fun j ↦ by
      simp only [detColSum_def, Int.cast_sub, Int.cast_mul]; ring⟩

private theorem exists_mul_detColSum {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    {z : Fin N → ℝ} (hsum : ∑ j : Fin N, z j = 0)
    (hlin : ∑ j : Fin N, z j • rayVec M j = 0) :
    ∃ c : ℝ, ∀ j : Fin N, z j = c * (detColSum W j : ℝ) := by
  simp_rw [rayVec_eq_fun] at hlin
  obtain ⟨s, t, hst⟩ := (hM.sum_smul_row_eq_zero_iff hW.isStandardWeight z).mp hlin
  have hsum_st : s * (sumA W : ℝ) + t * (sumB W : ℝ) = 0 := by
    calc s * (sumA W : ℝ) + t * (sumB W : ℝ)
        = ∑ j : Fin N, (s * (W 0 j : ℝ) + t * (W 1 j : ℝ)) := by
          simp only [sumA_def, sumB_def, Int.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      _ = ∑ j : Fin N, z j := Finset.sum_congr rfl fun j _ ↦ (hst j).symm
      _ = 0 := hsum
  have hfg : sumA W ≠ 0 ∨ sumB W ≠ 0 := by
    have hpos := hW.fanoIndex_pos
    rwa [fanoIndex_def, Int.gcd_pos_iff] at hpos
  rcases hfg with hA | hB
  · have hAR : (sumA W : ℝ) ≠ 0 := by exact_mod_cast hA
    refine ⟨-t / (sumA W : ℝ), fun j ↦ ?_⟩
    rw [hst j, detColSum_def]; push_cast; field_simp
    linear_combination (W 0 j : ℝ) * hsum_st
  · have hBR : (sumB W : ℝ) ≠ 0 := by exact_mod_cast hB
    refine ⟨s / (sumB W : ℝ), fun j ↦ ?_⟩
    rw [hst j, detColSum_def]; push_cast; field_simp
    linear_combination (W 1 j : ℝ) * hsum_st

/-- The vertices `{e_j | j ≠ i}` of the omitted-vertex simplex `Δ_i` are affinely independent:
any affine relation supported away from `i` vanishes identically. -/
theorem affineIndependent_deletedSimplex {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    (i : Fin N) {c : Fin N → ℝ} (hci : c i = 0) (hsum : ∑ j : Fin N, c j = 0)
    (hlin : ∑ j : Fin N, c j • rayVec M j = 0) : c = 0 := by
  obtain ⟨r, hr⟩ := exists_mul_detColSum hW hM hsum hlin
  have hdi : (detColSum W i : ℝ) ≠ 0 := by
    exact_mod_cast (isSimplicialWeight_iff W).mp hW.simplicial i
  have hr0 : r = 0 := (mul_eq_zero.mp ((hr i).symm.trans hci)).resolve_right hdi
  ext j; simp [hr j, hr0]

/-- The omitted ray vertex `e_i` never lies in the omitted-vertex simplex `Δ_i`. -/
theorem rayVec_notMem_deletedSimplex {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    (i : Fin N) : rayVec M i ∉ deletedSimplex M i := by
  classical
  intro hmem
  obtain ⟨w, hw0, hwi, hw1, hwx⟩ := (mem_deletedSimplex_iff M i _).mp hmem
  let z : Fin N → ℝ := fun j ↦ w j - if j = i then 1 else 0
  have hz_sum : ∑ j : Fin N, z j = 0 := by simp [z, Finset.sum_sub_distrib, hw1]
  have hz_lin : ∑ j : Fin N, z j • rayVec M j = 0 := by
    simp only [z, sub_smul, Finset.sum_sub_distrib, hwx]
    have : ∑ j : Fin N, (if j = i then (1 : ℝ) else 0) • rayVec M j = rayVec M i := by simp
    rw [this, sub_self]
  obtain ⟨c, hc⟩ := exists_mul_detColSum hW hM hz_sum hz_lin
  have hci : c * (detColSum W i : ℝ) = -1 := by
    have := hc i; simp [z, hwi] at this; linarith
  have hpr := (hasPicardRankTwo_iff W).mp hW.picardRankTwo
  rcases lt_or_gt_of_ne ((isSimplicialWeight_iff W).mp hW.simplicial i) with hi_neg | hi_pos
  · have hdi : (detColSum W i : ℝ) < 0 := by exact_mod_cast hi_neg
    obtain ⟨i', hi'mem, hi'ne⟩ := Finset.exists_mem_ne (show 1 < (sNeg W).card by omega) i
    have hdi' : (detColSum W i' : ℝ) < 0 := by exact_mod_cast (mem_sNeg W i').mp hi'mem
    have hwi' : w i' = c * (detColSum W i' : ℝ) := by simpa [z, hi'ne] using hc i'
    nlinarith [hw0 i']
  · have hdi : (0 : ℝ) < (detColSum W i : ℝ) := by exact_mod_cast hi_pos
    obtain ⟨i', hi'mem, hi'ne⟩ := Finset.exists_mem_ne (show 1 < (sPos W).card by omega) i
    have hdi' : (0 : ℝ) < (detColSum W i' : ℝ) := by exact_mod_cast (mem_sPos W i').mp hi'mem
    have hwi' : w i' = c * (detColSum W i' : ℝ) := by simpa [z, hi'ne] using hc i'
    nlinarith [hw0 i']

private theorem fanPolytope_eq_biUnion_of_sign {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    (σ : ℝ) (S : Finset (Fin N)) (hne : S.Nonempty)
    (hS : ∀ j, j ∈ S ↔ 0 < σ * (detColSum W j : ℝ)) :
    fanPolytope M = ⋃ i ∈ S, deletedSimplex M i := by
  refine Set.Subset.antisymm ?_ (Set.iUnion₂_subset fun i _ ↦ deletedSimplex_subset_fanPolytope M i)
  intro x hx
  obtain ⟨w, hw0, hw1, rfl⟩ := (mem_fanPolytope_iff M x).mp hx
  obtain ⟨i₀, hi₀, hmin⟩ :=
    Finset.exists_min_image S (fun i ↦ w i / (σ * (detColSum W i : ℝ))) hne
  have hdi₀ : 0 < σ * (detColSum W i₀ : ℝ) := (hS i₀).mp hi₀
  let t : ℝ := w i₀ / (σ * (detColSum W i₀ : ℝ))
  have ht0 : 0 ≤ t := div_nonneg (hw0 i₀) hdi₀.le
  let w' : Fin N → ℝ := fun j ↦ w j - t * (σ * (detColSum W j : ℝ))
  have hw'0 : ∀ j, 0 ≤ w' j := fun j ↦ by
    by_cases hj : j ∈ S
    · have hdj : 0 < σ * (detColSum W j : ℝ) := (hS j).mp hj
      have hmul : t * (σ * (detColSum W j : ℝ)) ≤ w j := (le_div_iff₀ hdj).mp (hmin j hj)
      dsimp [w']; linarith
    · have hdj : σ * (detColSum W j : ℝ) ≤ 0 := not_lt.mp (fun h ↦ hj ((hS j).mpr h))
      dsimp [w']; nlinarith [hw0 j]
  have hw'i₀ : w' i₀ = 0 := by dsimp [w', t]; rw [div_mul_cancel₀ _ hdi₀.ne', sub_self]
  have hw'1 : ∑ j : Fin N, w' j = 1 := by
    have hdet0 : ∑ j : Fin N, (detColSum W j : ℝ) = 0 := by exact_mod_cast sum_detColSum W
    simp only [w', Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, hdet0, mul_zero, sub_zero]
  have hw'x : ∑ j : Fin N, w' j • rayVec M j = ∑ j : Fin N, w j • rayVec M j := by
    simp only [w', sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
      sum_detColSum_smul_rayVec hW hM, smul_zero, sub_zero]
  refine Set.mem_iUnion₂.mpr ⟨i₀, hi₀, ?_⟩
  exact (mem_deletedSimplex_iff M i₀ _).mpr ⟨w', hw'0, hw'i₀, hw'1, hw'x⟩

/-- The fan polytope `P` is covered by the omitted-vertex simplices `Δ_i` indexed by `s_+`. -/
theorem fanPolytope_eq_biUnion_deletedSimplex_sPos {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M) :
    fanPolytope M = ⋃ i ∈ sPos W, deletedSimplex M i :=
  fanPolytope_eq_biUnion_of_sign hW hM 1 (sPos W)
    (Finset.card_pos.mp (by have := ((hasPicardRankTwo_iff W).mp hW.picardRankTwo).1; omega))
    fun j ↦ by
      rw [mem_sPos, one_mul]
      exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩

/-- The fan polytope `P` is covered by the omitted-vertex simplices `Δ_i` indexed by `s_-`. -/
theorem fanPolytope_eq_biUnion_deletedSimplex_sNeg {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M) :
    fanPolytope M = ⋃ i ∈ sNeg W, deletedSimplex M i :=
  fanPolytope_eq_biUnion_of_sign hW hM (-1) (sNeg W)
    (Finset.card_pos.mp (by have := ((hasPicardRankTwo_iff W).mp hW.picardRankTwo).2; omega))
    fun j ↦ by
      rw [mem_sNeg, neg_one_mul, Left.neg_pos_iff]
      exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩

private theorem deletedSimplex_inter_of_sign {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    {i₁ i₂ : Fin N} (hprod : 0 < (detColSum W i₁ : ℝ) * (detColSum W i₂ : ℝ)) :
    deletedSimplex M i₁ ∩ deletedSimplex M i₂ =
      convexHull ℝ (rayVec M '' {j : Fin N | j ≠ i₁ ∧ j ≠ i₂}) := by
  refine Set.Subset.antisymm ?_
    (Set.subset_inter
      (by rw [deletedSimplex_def]; exact convexHull_mono (Set.image_mono fun _ h ↦ h.1))
      (by rw [deletedSimplex_def]; exact convexHull_mono (Set.image_mono fun _ h ↦ h.2)))
  rintro x ⟨hx1, hx2⟩
  obtain ⟨w₁, hw₁0, hw₁i, hw₁1, hw₁x⟩ := (mem_deletedSimplex_iff M i₁ x).mp hx1
  obtain ⟨w₂, hw₂0, hw₂i, hw₂1, hw₂x⟩ := (mem_deletedSimplex_iff M i₂ x).mp hx2
  have hsum : ∑ j : Fin N, (w₁ j - w₂ j) = 0 := by rw [Finset.sum_sub_distrib, hw₁1, hw₂1, sub_self]
  have hlin : ∑ j : Fin N, (w₁ j - w₂ j) • rayVec M j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hw₁x, hw₂x, sub_self]
  obtain ⟨c, hc⟩ := exists_mul_detColSum hW hM hsum hlin
  have hi1 : -w₂ i₁ = c * (detColSum W i₁ : ℝ) := by simpa [hw₁i] using hc i₁
  have hi2 : w₁ i₂ = c * (detColSum W i₂ : ℝ) := by simpa [hw₂i] using hc i₂
  have hc0 : c = 0 := by
    have hsq : c ^ 2 * ((detColSum W i₁ : ℝ) * (detColSum W i₂ : ℝ)) ≤ 0 := by
      have hle : -(w₂ i₁ * w₁ i₂) ≤ 0 := by nlinarith [hw₂0 i₁, hw₁0 i₂]
      have heq : -(w₂ i₁ * w₁ i₂) = c ^ 2 * ((detColSum W i₁ : ℝ) * (detColSum W i₂ : ℝ)) := by
        linear_combination (w₁ i₂) * hi1 + (c * (detColSum W i₁ : ℝ)) * hi2
      linarith
    have hcsq : c ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left hsq hprod
    nlinarith [sq_nonneg c]
  have hw₁_i₂ : w₁ i₂ = 0 := by rw [hi2, hc0, zero_mul]
  refine (mem_convexHull_image_rayVec_iff M _ x).mpr ⟨w₁, hw₁0, fun j hj ↦ ?_, hw₁1, hw₁x⟩
  simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hj
  rcases hj with rfl | rfl
  · exact hw₁i
  · exact hw₁_i₂

/-- Any two simplices `Δ_{i₁}` and `Δ_{i₂}` with `i₁, i₂ ∈ s_+` intersect along their common
face `conv{e_j | j ≠ i₁, j ≠ i₂}`. -/
theorem deletedSimplex_inter_of_mem_sPos {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    {i₁ i₂ : Fin N} (h1 : i₁ ∈ sPos W) (h2 : i₂ ∈ sPos W) :
    deletedSimplex M i₁ ∩ deletedSimplex M i₂ =
      convexHull ℝ (rayVec M '' {j : Fin N | j ≠ i₁ ∧ j ≠ i₂}) :=
  deletedSimplex_inter_of_sign hW hM
    (mul_pos (by exact_mod_cast (mem_sPos W i₁).mp h1) (by exact_mod_cast (mem_sPos W i₂).mp h2))

/-- Any two simplices `Δ_{i₁}` and `Δ_{i₂}` with `i₁, i₂ ∈ s_-` intersect along their common
face `conv{e_j | j ≠ i₁, j ≠ i₂}`. -/
theorem deletedSimplex_inter_of_mem_sNeg {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    {i₁ i₂ : Fin N} (h1 : i₁ ∈ sNeg W) (h2 : i₂ ∈ sNeg W) :
    deletedSimplex M i₁ ∩ deletedSimplex M i₂ =
      convexHull ℝ (rayVec M '' {j : Fin N | j ≠ i₁ ∧ j ≠ i₂}) :=
  deletedSimplex_inter_of_sign hW hM
    (mul_pos_of_neg_of_neg (by exact_mod_cast (mem_sNeg W i₁).mp h1)
      (by exact_mod_cast (mem_sNeg W i₂).mp h2))

private theorem isMostlyEmptyPolytope_iff_forall_of_cover {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    {S : Finset (Fin N)} (hcov : fanPolytope M = ⋃ i ∈ S, deletedSimplex M i) :
    IsMostlyEmptyPolytope M ↔ ∀ i ∈ S, IsMostlyEmptySimplex M i := by
  rw [isMostlyEmptyPolytope_iff]
  constructor
  · intro hP i _
    rw [isMostlyEmptySimplex_iff]
    intro z hz
    rcases hP z (deletedSimplex_subset_fanPolytope M i hz) with rfl | ⟨j, rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨j, ?_, rfl⟩
      rintro rfl
      exact rayVec_notMem_deletedSimplex hW hM j ((rayVec_eq_intCastMap M j).symm ▸ hz)
  · intro hS z hz
    rw [hcov] at hz
    obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp hz
    rcases (isMostlyEmptySimplex_iff M i).mp (hS i hi) z hzi with rfl | ⟨j, _, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨j, rfl⟩

/-- The fan polytope `P` is mostly empty if and only if every simplex `Δ_i` for `i ∈ s_+` is
mostly empty. -/
theorem isMostlyEmptyPolytope_iff_forall_sPos {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M) :
    IsMostlyEmptyPolytope M ↔ ∀ i ∈ sPos W, IsMostlyEmptySimplex M i :=
  isMostlyEmptyPolytope_iff_forall_of_cover hW hM (fanPolytope_eq_biUnion_deletedSimplex_sPos hW hM)

/-- The fan polytope `P` is mostly empty if and only if every simplex `Δ_i` for `i ∈ s_-` is
mostly empty. -/
theorem isMostlyEmptyPolytope_iff_forall_sNeg {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M) :
    IsMostlyEmptyPolytope M ↔ ∀ i ∈ sNeg W, IsMostlyEmptySimplex M i :=
  isMostlyEmptyPolytope_iff_forall_of_cover hW hM (fanPolytope_eq_biUnion_deletedSimplex_sNeg hW hM)

end Triangulation

/-! ### 2. Integer parameters and barycentric relations -/

section Parameters

variable {N : ℕ}

/-- The greatest common divisor `g_i = gcd(a_i, b_i)` of column `i` of `W`. -/
def colGcd (W : Matrix (Fin 2) (Fin N) ℤ) (i : Fin N) : ℕ :=
  Int.gcd (W 0 i) (W 1 i)

theorem colGcd_def (W : Matrix (Fin 2) (Fin N) ℤ) (i : Fin N) :
    colGcd W i = Int.gcd (W 0 i) (W 1 i) := by rfl

/-- The reduced minor `α_i^j = (a_j b_i - b_j a_i) / g_i`. -/
def alphaEntry (W : Matrix (Fin 2) (Fin N) ℤ) (i j : Fin N) : ℤ :=
  (W 0 j * W 1 i - W 1 j * W 0 i) / (colGcd W i : ℤ)

theorem alphaEntry_def (W : Matrix (Fin 2) (Fin N) ℤ) (i j : Fin N) :
    alphaEntry W i j = (W 0 j * W 1 i - W 1 j * W 0 i) / (colGcd W i : ℤ) := by rfl

/-- The sum `α_i = ∑_j α_i^j`. -/
def alphaSum (W : Matrix (Fin 2) (Fin N) ℤ) (i : Fin N) : ℤ :=
  ∑ j : Fin N, alphaEntry W i j

theorem alphaSum_def (W : Matrix (Fin 2) (Fin N) ℤ) (i : Fin N) :
    alphaSum W i = ∑ j : Fin N, alphaEntry W i j := by rfl

/-- The Bézout weight entry `β_i^j = -A a_j - B b_j`. -/
def betaEntry (W : Matrix (Fin 2) (Fin N) ℤ) (A B : ℤ) (j : Fin N) : ℤ :=
  -A * W 0 j - B * W 1 j

theorem betaEntry_def (W : Matrix (Fin 2) (Fin N) ℤ) (A B : ℤ) (j : Fin N) :
    betaEntry W A B j = -A * W 0 j - B * W 1 j := by rfl

/-- The sum `β_i = ∑_j β_i^j`. -/
def betaSum (W : Matrix (Fin 2) (Fin N) ℤ) (A B : ℤ) : ℤ :=
  ∑ j : Fin N, betaEntry W A B j

theorem betaSum_def (W : Matrix (Fin 2) (Fin N) ℤ) (A B : ℤ) :
    betaSum W A B = ∑ j : Fin N, betaEntry W A B j := by rfl

/-- The signed parameter `f_i = α_i g_i / gcd(g_i, β_i)`. -/
def fSigned (W : Matrix (Fin 2) (Fin N) ℤ) (A B : ℤ) (i : Fin N) : ℤ :=
  (alphaSum W i * (colGcd W i : ℤ)) / (Int.gcd (colGcd W i : ℤ) (betaSum W A B) : ℤ)

theorem fSigned_def (W : Matrix (Fin 2) (Fin N) ℤ) (A B : ℤ) (i : Fin N) :
    fSigned W A B i =
      (alphaSum W i * (colGcd W i : ℤ)) / (Int.gcd (colGcd W i : ℤ) (betaSum W A B) : ℤ) := by
  rfl

/-- The unsigned parameter `|f_i|`. -/
def fAbs (W : Matrix (Fin 2) (Fin N) ℤ) (A B : ℤ) (i : Fin N) : ℕ :=
  (fSigned W A B i).natAbs

theorem fAbs_def (W : Matrix (Fin 2) (Fin N) ℤ) (A B : ℤ) (i : Fin N) :
    fAbs W A B i = (fSigned W A B i).natAbs := by rfl

/-- Exact divisibility identity `α_i^j * g_i = a_j b_i - b_j a_i`. -/
theorem alphaEntry_mul_colGcd (W : Matrix (Fin 2) (Fin N) ℤ) (i j : Fin N) :
    alphaEntry W i j * (colGcd W i : ℤ) = W 0 j * W 1 i - W 1 j * W 0 i := by
  rw [alphaEntry_def]
  exact Int.ediv_mul_cancel (by
    rw [colGcd_def]
    exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _))

/-- Diagonal vanishing `α_i^i = 0`. -/
@[simp]
theorem alphaEntry_self (W : Matrix (Fin 2) (Fin N) ℤ) (i : Fin N) :
    alphaEntry W i i = 0 := by
  rw [alphaEntry_def, show W 0 i * W 1 i - W 1 i * W 0 i = 0 by ring, Int.zero_ediv]

/-- The sum `α_i` satisfies `α_i * g_i = -(a_i b - b_i a)`. -/
theorem alphaSum_mul_colGcd (W : Matrix (Fin 2) (Fin N) ℤ) (i : Fin N) :
    alphaSum W i * (colGcd W i : ℤ) = -detColSum W i := by
  rw [alphaSum_def, Finset.sum_mul]
  simp_rw [alphaEntry_mul_colGcd]
  rw [detColSum_def, sumA_def, sumB_def, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul]
  ring

/-- For an admissible weight matrix, every column gcd `g_i` is strictly positive. -/
theorem colGcd_pos {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W) (i : Fin N) :
    0 < colGcd W i := by
  rw [colGcd_def, Int.gcd_pos_iff]
  exact (hasNonzeroColumns_iff W).mp hW.hasNonzeroColumns i

/-- For an admissible weight matrix, `α_i ≠ 0`. -/
theorem alphaSum_ne_zero {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W) (i : Fin N) :
    alphaSum W i ≠ 0 := by
  intro h0
  have h := alphaSum_mul_colGcd W i
  rw [h0, zero_mul] at h
  exact (isSimplicialWeight_iff W).mp hW.simplicial i (by linarith)

/-- For `i ∈ s_-`, `α_i > 0`. -/
theorem alphaSum_pos_of_mem_sNeg {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W)
    {i : Fin N} (hi : i ∈ sNeg W) : 0 < alphaSum W i := by
  have hg : (0 : ℤ) < (colGcd W i : ℤ) := Int.natCast_pos.mpr (colGcd_pos hW i)
  have hdet : detColSum W i < 0 := (mem_sNeg W i).mp hi
  nlinarith [alphaSum_mul_colGcd W i]

/-- For `i ∈ s_+`, `α_i < 0`. -/
theorem alphaSum_neg_of_mem_sPos {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W)
    {i : Fin N} (hi : i ∈ sPos W) : alphaSum W i < 0 := by
  have hg : (0 : ℤ) < (colGcd W i : ℤ) := Int.natCast_pos.mpr (colGcd_pos hW i)
  have hdet : 0 < detColSum W i := (mem_sPos W i).mp hi
  nlinarith [alphaSum_mul_colGcd W i]

/-- When `A a_i + B b_i = g_i`, the `i`-th entry of `β_i` is `-g_i`. -/
theorem betaEntry_self {W : Matrix (Fin 2) (Fin N) ℤ} (i : Fin N) {A B : ℤ}
    (hAB : A * W 0 i + B * W 1 i = (colGcd W i : ℤ)) :
    betaEntry W A B i = -(colGcd W i : ℤ) := by
  rw [betaEntry_def]; linarith

/-- Exact divisibility identity `f_i * gcd(g_i, β_i) = α_i * g_i`. -/
theorem fSigned_mul_gcd (W : Matrix (Fin 2) (Fin N) ℤ) (A B : ℤ) (i : Fin N) :
    fSigned W A B i * (Int.gcd (colGcd W i : ℤ) (betaSum W A B) : ℤ) =
      alphaSum W i * (colGcd W i : ℤ) := by
  rw [fSigned_def]
  exact Int.ediv_mul_cancel (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)

/-- For an admissible weight matrix, `f_i ≠ 0`. -/
theorem fSigned_ne_zero {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W)
    (A B : ℤ) (i : Fin N) : fSigned W A B i ≠ 0 := by
  intro h0
  have h := fSigned_mul_gcd W A B i
  rw [h0, zero_mul] at h
  have hg : (colGcd W i : ℤ) ≠ 0 := by exact_mod_cast (colGcd_pos hW i).ne'
  exact alphaSum_ne_zero hW i ((mul_eq_zero.mp h.symm).resolve_right hg)

/-- For `i ∈ s_-`, `f_i > 0`. -/
theorem fSigned_pos_of_mem_sNeg {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W)
    (A B : ℤ) {i : Fin N} (hi : i ∈ sNeg W) : 0 < fSigned W A B i := by
  have hg : (0 : ℤ) < (colGcd W i : ℤ) := Int.natCast_pos.mpr (colGcd_pos hW i)
  have hd : (0 : ℤ) < (Int.gcd (colGcd W i : ℤ) (betaSum W A B) : ℤ) :=
    Int.natCast_pos.mpr (Int.gcd_pos_iff.mpr (Or.inl hg.ne'))
  nlinarith [alphaSum_pos_of_mem_sNeg hW hi, fSigned_mul_gcd W A B i]

/-- For `i ∈ s_+`, `f_i < 0`. -/
theorem fSigned_neg_of_mem_sPos {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W)
    (A B : ℤ) {i : Fin N} (hi : i ∈ sPos W) : fSigned W A B i < 0 := by
  have hg : (0 : ℤ) < (colGcd W i : ℤ) := Int.natCast_pos.mpr (colGcd_pos hW i)
  have hd : (0 : ℤ) < (Int.gcd (colGcd W i : ℤ) (betaSum W A B) : ℤ) :=
    Int.natCast_pos.mpr (Int.gcd_pos_iff.mpr (Or.inl hg.ne'))
  nlinarith [alphaSum_neg_of_mem_sPos hW hi, fSigned_mul_gcd W A B i]

/-- For an admissible weight matrix, `|f_i| > 0`. -/
theorem fAbs_pos {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W)
    (A B : ℤ) (i : Fin N) : 0 < fAbs W A B i := by
  rw [fAbs_def]; exact Int.natAbs_pos.mpr (fSigned_ne_zero hW A B i)

/-- The `2 × 2` change-of-basis matrix `[[b_i / g_i, -a_i / g_i], [A, B]]` lies in `SL_2(ℤ)`
whenever `A a_i + B b_i = g_i`. -/
theorem sl2_transform_matrix {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W)
    (i : Fin N) {A B : ℤ} (hAB : A * W 0 i + B * W 1 i = (colGcd W i : ℤ)) :
    (Matrix.of
      ![![W 1 i / (colGcd W i : ℤ), -(W 0 i / (colGcd W i : ℤ))], ![A, B]]).det = 1 := by
  have hg : (colGcd W i : ℤ) ≠ 0 := by exact_mod_cast (colGcd_pos hW i).ne'
  have hp : (W 0 i / (colGcd W i : ℤ)) * (colGcd W i : ℤ) = W 0 i :=
    Int.ediv_mul_cancel (colGcd_def W i ▸ Int.gcd_dvd_left _ _)
  have hq : (W 1 i / (colGcd W i : ℤ)) * (colGcd W i : ℤ) = W 1 i :=
    Int.ediv_mul_cancel (colGcd_def W i ▸ Int.gcd_dvd_right _ _)
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  apply mul_right_cancel₀ hg
  linear_combination A * hp + B * hq + hAB

private theorem alphaEntry_eq_linComb {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W)
    (i j : Fin N) :
    alphaEntry W i j =
      (W 1 i / (colGcd W i : ℤ)) * W 0 j - (W 0 i / (colGcd W i : ℤ)) * W 1 j := by
  have hg : (colGcd W i : ℤ) ≠ 0 := by exact_mod_cast (colGcd_pos hW i).ne'
  have hp : (W 0 i / (colGcd W i : ℤ)) * (colGcd W i : ℤ) = W 0 i :=
    Int.ediv_mul_cancel (colGcd_def W i ▸ Int.gcd_dvd_left _ _)
  have hq : (W 1 i / (colGcd W i : ℤ)) * (colGcd W i : ℤ) = W 1 i :=
    Int.ediv_mul_cancel (colGcd_def W i ▸ Int.gcd_dvd_right _ _)
  apply mul_right_cancel₀ hg
  rw [alphaEntry_mul_colGcd]
  linear_combination -W 0 j * hq + W 1 j * hp

/-- The transformed weight matrix has entries `α_i^j` in row 0 and `-β_i^j` in row 1. -/
theorem sl2_transform_matrix_mul {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W)
    (i j : Fin N) (A B : ℤ) :
    let U : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of ![![W 1 i / (colGcd W i : ℤ), -(W 0 i / (colGcd W i : ℤ))], ![A, B]]
    (U * W) 0 j = alphaEntry W i j ∧ (U * W) 1 j = -betaEntry W A B j := by
  constructor
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, alphaEntry_eq_linComb hW i j]
    ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, betaEntry_def]
    ring

/-- The barycentric relation `∑_j α_i^j • e_j = 0`. -/
theorem sum_alphaEntry_smul_row {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    (i : Fin N) : ∑ j : Fin N, alphaEntry W i j • M j = 0 := by
  calc ∑ j : Fin N, alphaEntry W i j • M j
      = (W 1 i / (colGcd W i : ℤ)) • (∑ j : Fin N, W 0 j • M j) -
          (W 0 i / (colGcd W i : ℤ)) • (∑ j : Fin N, W 1 j • M j) := by
        simp only [Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [alphaEntry_eq_linComb hW i j, sub_smul]
    _ = 0 := by
        rw [hM.sum_weight_smul_row 0, hM.sum_weight_smul_row 1, smul_zero, smul_zero, sub_self]

/-- The deleted barycentric relation `∑_{j ≠ i} α_i^j • e_j = 0`. -/
theorem sum_erase_alphaEntry_smul_row {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    (i : Fin N) : ∑ j ∈ Finset.univ.erase i, alphaEntry W i j • M j = 0 := by
  have htot := sum_alphaEntry_smul_row hW hM i
  rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ i), alphaEntry_self, zero_smul, zero_add] at htot

/-- The relation `∑_j β_i^j • e_j = 0`. -/
theorem sum_betaEntry_smul_row {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hM : IsKernelBasis W M) (A B : ℤ) :
    ∑ j : Fin N, betaEntry W A B j • M j = 0 := by
  calc ∑ j : Fin N, betaEntry W A B j • M j
      = (-A) • (∑ j : Fin N, W 0 j • M j) - B • (∑ j : Fin N, W 1 j • M j) := by
        simp only [Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [betaEntry_def, sub_smul]
    _ = 0 := by
        rw [hM.sum_weight_smul_row 0, hM.sum_weight_smul_row 1, smul_zero, smul_zero, sub_self]

/-- The deleted barycentric relation `∑_{j ≠ i} β_i^j • e_j = g_i • e_i`. -/
theorem sum_erase_betaEntry_smul_row {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hM : IsKernelBasis W M) (i : Fin N)
    {A B : ℤ} (hAB : A * W 0 i + B * W 1 i = (colGcd W i : ℤ)) :
    ∑ j ∈ Finset.univ.erase i, betaEntry W A B j • M j = (colGcd W i : ℤ) • M i := by
  have htot := sum_betaEntry_smul_row hM A B
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), betaEntry_self i hAB, neg_smul] at htot
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using htot)

end Parameters

/-! ### 3. Repaired criterion and origin-membership specialization -/

section Criterion

variable {N : ℕ}

/-- The fractional-part test coordinate `{k α_i^j / |f_i| + l β_i^j / g_i} ∈ ℚ`. -/
def testCoord (W : Matrix (Fin 2) (Fin N) ℤ) (A B : ℤ) (i : Fin N) (k l : ℕ) (j : Fin N) : ℚ :=
  Int.fract
    (((k : ℚ) * (alphaEntry W i j : ℚ)) / (fAbs W A B i : ℚ) +
      ((l : ℚ) * (betaEntry W A B j : ℚ)) / (colGcd W i : ℚ))

theorem testCoord_def (W : Matrix (Fin 2) (Fin N) ℤ) (A B : ℤ) (i : Fin N) (k l : ℕ) (j : Fin N) :
    testCoord W A B i k l j =
      Int.fract
        (((k : ℚ) * (alphaEntry W i j : ℚ)) / (fAbs W A B i : ℚ) +
          ((l : ℚ) * (betaEntry W A B j : ℚ)) / (colGcd W i : ℚ)) := by rfl

/-- The verbatim fractional-part criterion using the signed range `0 ≤ k < f_i` and fractional
part on the right-hand side. -/
def VerbatimProp3Criterion (W : Matrix (Fin 2) (Fin N) ℤ) (A B : ℤ) (i : Fin N) : Prop :=
  ∀ k : ℤ, 0 ≤ k → k < fSigned W A B i →
    ∀ l : ℤ, 0 ≤ l → l < (colGcd W i : ℤ) →
      (∑ j : Fin N,
        Int.fract (((k : ℚ) * (alphaEntry W i j : ℚ)) / (fSigned W A B i : ℚ) +
          ((l : ℚ) * (betaEntry W A B j : ℚ)) / (colGcd W i : ℚ))) = 1 →
      ∀ j : Fin N,
        Int.fract (((k : ℚ) * (alphaEntry W i j : ℚ)) / (fSigned W A B i : ℚ) +
          ((l : ℚ) * (betaEntry W A B j : ℚ)) / (colGcd W i : ℚ)) =
          Int.fract ((alphaEntry W i j : ℚ) / (alphaSum W i : ℚ))

theorem verbatimProp3Criterion_iff (W : Matrix (Fin 2) (Fin N) ℤ) (A B : ℤ) (i : Fin N) :
    VerbatimProp3Criterion W A B i ↔
      ∀ k : ℤ, 0 ≤ k → k < fSigned W A B i →
        ∀ l : ℤ, 0 ≤ l → l < (colGcd W i : ℤ) →
          (∑ j : Fin N,
            Int.fract (((k : ℚ) * (alphaEntry W i j : ℚ)) / (fSigned W A B i : ℚ) +
              ((l : ℚ) * (betaEntry W A B j : ℚ)) / (colGcd W i : ℚ))) = 1 →
          ∀ j : Fin N,
            Int.fract (((k : ℚ) * (alphaEntry W i j : ℚ)) / (fSigned W A B i : ℚ) +
              ((l : ℚ) * (betaEntry W A B j : ℚ)) / (colGcd W i : ℚ)) =
              Int.fract ((alphaEntry W i j : ℚ) / (alphaSum W i : ℚ)) := by rfl

private theorem sum_alphaEntry_smul_rayVec {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    (i : Fin N) : ∑ j : Fin N, (alphaEntry W i j : ℝ) • rayVec M j = 0 := by
  have h := congrArg (intCastMap (N - 2)) (sum_alphaEntry_smul_row hW hM i)
  ext c; simpa [Finset.sum_apply] using congrFun h c

private theorem sum_betaEntry_smul_rayVec {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hM : IsKernelBasis W M) (A B : ℤ) :
    ∑ j : Fin N, (betaEntry W A B j : ℝ) • rayVec M j = 0 := by
  have h := congrArg (intCastMap (N - 2)) (sum_betaEntry_smul_row hM A B)
  ext c; simpa [Finset.sum_apply] using congrFun h c

private theorem exists_alpha_beta_comb {W : Matrix (Fin 2) (Fin N) ℤ}
    (hW : IsAdmissibleWeight W) (i : Fin N) {A B : ℤ}
    (hAB : A * W 0 i + B * W 1 i = (colGcd W i : ℤ)) (z : Fin N → ℝ)
    (hz : ∃ s t : ℝ, ∀ j : Fin N, z j = s * (W 0 j : ℝ) + t * (W 1 j : ℝ)) :
    ∃ s' t' : ℝ, ∀ j : Fin N,
      z j = s' * (alphaEntry W i j : ℝ) + t' * (betaEntry W A B j : ℝ) := by
  obtain ⟨s, t, hst⟩ := hz
  let p : ℤ := W 0 i / (colGcd W i : ℤ)
  let q : ℤ := W 1 i / (colGcd W i : ℤ)
  have hdet : (A : ℝ) * (p : ℝ) + (B : ℝ) * (q : ℝ) = 1 := by
    have h1 := sl2_transform_matrix hW i hAB
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have hZ : A * p + B * q = 1 := by dsimp [p, q]; linarith
    exact_mod_cast hZ
  refine ⟨s * (B : ℝ) - t * (A : ℝ), -s * (p : ℝ) - t * (q : ℝ), fun j ↦ ?_⟩
  have hα : (alphaEntry W i j : ℝ) = (q : ℝ) * (W 0 j : ℝ) - (p : ℝ) * (W 1 j : ℝ) := by
    exact_mod_cast alphaEntry_eq_linComb hW i j
  rw [hst j, hα, betaEntry_def]; push_cast
  linear_combination -(s * (W 0 j : ℝ) + t * (W 1 j : ℝ)) * hdet

private theorem exists_nat_mod_decomp (n : ℤ) {m : ℕ} (hm : 0 < m) :
    ∃ (r : ℕ) (q : ℤ), r < m ∧ (n : ℝ) / (m : ℝ) = (r : ℝ) / (m : ℝ) + (q : ℝ) := by
  have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨(n % (m : ℤ)).toNat, n / (m : ℤ), ?_, ?_⟩
  · have hlt : ((n % (m : ℤ)).toNat : ℤ) < (m : ℤ) := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg n hmZ.ne')]
      exact Int.emod_lt_of_pos n hmZ
    exact_mod_cast hlt
  · have hmodZ : ((n % (m : ℤ)).toNat : ℤ) + (m : ℤ) * (n / (m : ℤ)) = n := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg n hmZ.ne')]
      exact Int.emod_add_mul_ediv n (m : ℤ)
    have hmodR := congrArg (Int.cast : ℤ → ℝ) hmodZ
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hmodR
    rw [← hmodR, add_div, mul_div_cancel_left₀ _ hmR]

/-- The origin lies in the simplex `Δ_i` if and only if all normalized weights `α_i^j / α_i` are
non-negative. -/
theorem zero_mem_deletedSimplex_iff {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    (i : Fin N) :
    (0 : Fin (N - 2) → ℝ) ∈ deletedSimplex M i ↔
      ∀ j : Fin N, 0 ≤ (alphaEntry W i j : ℚ) / (alphaSum W i : ℚ) := by
  have hαR : (alphaSum W i : ℝ) ≠ 0 := by exact_mod_cast alphaSum_ne_zero hW i
  have hsum_α : ∑ j : Fin N, (alphaEntry W i j : ℝ) / (alphaSum W i : ℝ) = 1 := by
    rw [← Finset.sum_div]
    have hnum : (∑ j : Fin N, (alphaEntry W i j : ℝ)) = (alphaSum W i : ℝ) := by
      rw [alphaSum_def]; push_cast; rfl
    rw [hnum, div_self hαR]
  have hlin_α : ∑ j : Fin N, ((alphaEntry W i j : ℝ) / (alphaSum W i : ℝ)) • rayVec M j = 0 := by
    simp_rw [div_eq_inv_mul, mul_smul]
    rw [← Finset.smul_sum, sum_alphaEntry_smul_rayVec hW hM i, smul_zero]
  rw [mem_deletedSimplex_iff]
  constructor
  · rintro ⟨w, hw0, hwi, hw1, hwx⟩ j
    let c : Fin N → ℝ := fun k ↦ w k - (alphaEntry W i k : ℝ) / (alphaSum W i : ℝ)
    have hci : c i = 0 := by simp [c, hwi]
    have hcsum : ∑ k : Fin N, c k = 0 := by
      simp only [c, Finset.sum_sub_distrib, hw1, hsum_α, sub_self]
    have hclin : ∑ k : Fin N, c k • rayVec M k = 0 := by
      simp only [c, sub_smul, Finset.sum_sub_distrib, hwx, hlin_α, sub_self]
    have hc0 := congrFun (affineIndependent_deletedSimplex hW hM i hci hcsum hclin) j
    have hwj : (0 : ℝ) ≤ (alphaEntry W i j : ℝ) / (alphaSum W i : ℝ) := by
      linarith [hw0 j, sub_eq_zero.mp hc0]
    exact_mod_cast hwj
  · intro hnonneg
    refine ⟨fun j ↦ (alphaEntry W i j : ℝ) / (alphaSum W i : ℝ),
      fun j ↦ by dsimp only; exact_mod_cast hnonneg j, by simp, hsum_α, hlin_α⟩

/-- Necessary and sufficient fractional-part criterion for the omitted-vertex simplex `Δ_i` to be
mostly empty, valid for every column `i` and any Bézout pair `A a_i + B b_i = g_i`. -/
theorem isMostlyEmptySimplex_iff_criterion {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    (i : Fin N) {A B : ℤ} (hAB : A * W 0 i + B * W 1 i = (colGcd W i : ℤ)) :
    IsMostlyEmptySimplex M i ↔
      ∀ k < fAbs W A B i, ∀ l < colGcd W i,
        (∑ j : Fin N, testCoord W A B i k l j) = 1 →
        ∀ j : Fin N, testCoord W A B i k l j = (alphaEntry W i j : ℚ) / (alphaSum W i : ℚ) := by
  have hg_pos : 0 < colGcd W i := colGcd_pos hW i
  have hf_pos : 0 < fAbs W A B i := fAbs_pos hW A B i
  have hα_ne : (alphaSum W i : ℝ) ≠ 0 := by exact_mod_cast alphaSum_ne_zero hW i
  constructor
  · intro hME k _ l _ hsum
    let v : Fin N → ℚ := fun j ↦
      ((k : ℚ) * (alphaEntry W i j : ℚ)) / (fAbs W A B i : ℚ) +
        ((l : ℚ) * (betaEntry W A B j : ℚ)) / (colGcd W i : ℚ)
    let w : Fin N → ℝ := fun j ↦ (testCoord W A B i k l j : ℝ)
    have htc : ∀ j, testCoord W A B i k l j = Int.fract (v j) := fun _ ↦ testCoord_def ..
    have hw0 : ∀ j, 0 ≤ w j := fun j ↦ by
      dsimp [w]; rw [htc j]; exact_mod_cast Int.fract_nonneg (v j)
    have hw_lt : ∀ j, w j < 1 := fun j ↦ by
      dsimp [w]; rw [htc j]; exact_mod_cast Int.fract_lt_one (v j)
    have hvi : v i = ((-(l : ℤ) : ℤ) : ℚ) := by
      have hgQ : (colGcd W i : ℚ) ≠ 0 := by exact_mod_cast hg_pos.ne'
      dsimp [v]; rw [alphaEntry_self, betaEntry_self i hAB]; push_cast; field_simp; ring
    have hwi : w i = 0 := by dsimp [w]; rw [htc i, hvi, Int.fract_intCast]; simp
    have hw1 : ∑ j : Fin N, w j = 1 := by
      have hcast : ((∑ j : Fin N, testCoord W A B i k l j : ℚ) : ℝ) = 1 := by rw [hsum]; simp
      simpa [w] using hcast
    have hv_lin : ∑ j : Fin N, (v j : ℝ) • rayVec M j = 0 := by
      have h1 : ∑ j : Fin N, (v j : ℝ) • rayVec M j =
          ((k : ℝ) / (fAbs W A B i : ℝ)) • (∑ j : Fin N, (alphaEntry W i j : ℝ) • rayVec M j) +
            ((l : ℝ) / (colGcd W i : ℝ)) • (∑ j : Fin N, (betaEntry W A B j : ℝ) • rayVec M j) := by
        simp only [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← add_smul]; congr 1; dsimp [v]; push_cast; ring
      rw [h1, sum_alphaEntry_smul_rayVec hW hM i, sum_betaEntry_smul_rayVec hM A B,
        smul_zero, smul_zero, add_zero]
    let z : Fin (N - 2) → ℤ := -∑ j : Fin N, ⌊v j⌋ • M j
    have hz_eq : intCastMap (N - 2) z = ∑ j : Fin N, w j • rayVec M j := by
      have hsub : ∑ j : Fin N, w j • rayVec M j =
          (∑ j : Fin N, (v j : ℝ) • rayVec M j) - ∑ j : Fin N, (⌊v j⌋ : ℝ) • rayVec M j := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [← sub_smul]; congr 1; dsimp [w]; rw [htc j, Int.fract]; push_cast; rfl
      rw [hsub, hv_lin, zero_sub]
      ext c; simp [z, Finset.sum_apply]
    have hz0 : z = 0 := by
      rcases (isMostlyEmptySimplex_iff M i).mp hME z
          ((mem_deletedSimplex_iff M i _).mpr ⟨w, hw0, hwi, hw1, hz_eq.symm⟩) with
        hz0 | ⟨j₀, hj₀i, hzj₀⟩
      · exact hz0
      · exfalso
        let c : Fin N → ℝ := fun j ↦ w j - if j = j₀ then 1 else 0
        have hclin : ∑ j : Fin N, c j • rayVec M j = 0 := by
          simp only [c, sub_smul, Finset.sum_sub_distrib, ← hz_eq, hzj₀, ← rayVec_eq_intCastMap]
          have : ∑ j : Fin N, (if j = j₀ then (1 : ℝ) else 0) • rayVec M j = rayVec M j₀ := by simp
          rw [this, sub_self]
        have hc0 := congrFun (affineIndependent_deletedSimplex hW hM i
          (by simp [c, hwi, hj₀i.symm]) (by simp [c, Finset.sum_sub_distrib, hw1]) hclin) j₀
        linarith [hw_lt j₀, show w j₀ = 1 by simpa [c, sub_eq_zero] using hc0]
    have hw_lin0 : ∑ j : Fin N, w j • rayVec M j = 0 := by rw [← hz_eq, hz0, map_zero]
    let c : Fin N → ℝ := fun j ↦ w j - (alphaEntry W i j : ℝ) / (alphaSum W i : ℝ)
    have hcsum : ∑ j : Fin N, c j = 0 := by
      rw [Finset.sum_sub_distrib, hw1, ← Finset.sum_div]
      have hnum : (∑ j : Fin N, (alphaEntry W i j : ℝ)) = (alphaSum W i : ℝ) := by
        rw [alphaSum_def]; push_cast; rfl
      rw [hnum, div_self hα_ne, sub_self]
    have hclin : ∑ j : Fin N, c j • rayVec M j = 0 := by
      simp only [c, sub_smul, Finset.sum_sub_distrib, hw_lin0, zero_sub, neg_eq_zero]
      simp_rw [div_eq_inv_mul, mul_smul]
      rw [← Finset.smul_sum, sum_alphaEntry_smul_rayVec hW hM i, smul_zero]
    intro j
    have hc0 := congrFun (affineIndependent_deletedSimplex hW hM i (by simp [c, hwi]) hcsum hclin) j
    have hR : (testCoord W A B i k l j : ℝ) = (alphaEntry W i j : ℝ) / (alphaSum W i : ℝ) :=
      sub_eq_zero.mp hc0
    exact_mod_cast hR
  · intro hcrit
    rw [isMostlyEmptySimplex_iff]
    intro z hz
    obtain ⟨w, hw0, hwi, hw1, hwx⟩ := (mem_deletedSimplex_iff M i _).mp hz
    have hw_le : ∀ j, w j ≤ 1 := fun j ↦
      hw1 ▸ Finset.single_le_sum (fun k _ ↦ hw0 k) (Finset.mem_univ j)
    by_cases hex : ∃ j₀ : Fin N, w j₀ = 1
    · obtain ⟨j₀, hj₀⟩ := hex
      have hj₀i : j₀ ≠ i := fun h ↦ by rw [h, hwi] at hj₀; norm_num at hj₀
      have hother : ∀ j : Fin N, j ≠ j₀ → w j = 0 := fun j hjj₀ ↦ by
        have hsum_er : ∑ k ∈ Finset.univ.erase j₀, w k = 0 := by
          linarith [Finset.add_sum_erase Finset.univ w (Finset.mem_univ j₀)]
        exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hw0 k).mp hsum_er j
          (Finset.mem_erase.mpr ⟨hjj₀, Finset.mem_univ j⟩)
      have hzeq : intCastMap (N - 2) z = intCastMap (N - 2) (M j₀) := by
        rw [← hwx, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hj₀, one_smul]
        have h0 : ∑ k ∈ Finset.univ.erase j₀, w k • rayVec M k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by rw [hother k (Finset.mem_erase.mp hk).1, zero_smul]
        rw [h0, add_zero, rayVec_eq_intCastMap]
      exact Or.inr ⟨j₀, hj₀i, (isIntegralLattice_intCastMap (N - 2)).injective hzeq⟩
    · left
      push Not at hex
      have hw_lt : ∀ j, w j < 1 := fun j ↦ lt_of_le_of_ne (hw_le j) (hex j)
      obtain ⟨u, hu⟩ := hM.surjective_transpose_mulVecLin hW.isStandardWeight z
      have hu_eq : ∑ j : Fin N, (u j : ℝ) • rayVec M j = intCastMap (N - 2) z := by
        ext c
        have hc : ∑ j : Fin N, u j * M j c = z c := by
          simpa [Matrix.mulVecLin_apply, Matrix.vecMul, dotProduct] using congrFun hu c
        simpa [Finset.sum_apply] using congrArg (Int.cast : ℤ → ℝ) hc
      have hdiff_lin : ∑ j : Fin N, (w j - (u j : ℝ)) • (fun c ↦ (M j c : ℝ)) = 0 := by
        simp_rw [← rayVec_eq_fun]
        simp only [sub_smul, Finset.sum_sub_distrib, hwx, hu_eq, sub_self]
      obtain ⟨s, t, hst⟩ := exists_alpha_beta_comb hW i hAB _
        ((hM.sum_smul_row_eq_zero_iff hW.isStandardWeight _).mp hdiff_lin)
      have hgR : (colGcd W i : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
      have ht_eq : t = (u i : ℝ) / (colGcd W i : ℝ) := by
        have hi := hst i; rw [hwi, alphaEntry_self, betaEntry_self i hAB] at hi
        push_cast at hi; rw [eq_div_iff hgR]; linarith
      obtain ⟨l, ql, hl_lt, hl_decomp⟩ := exists_nat_mod_decomp (u i) hg_pos
      let u' : Fin N → ℤ := fun j ↦ u j + ql * betaEntry W A B j
      have hw_u' : ∀ j : Fin N, w j = (u' j : ℝ) + s * (alphaEntry W i j : ℝ) +
          ((l : ℝ) / (colGcd W i : ℝ)) * (betaEntry W A B j : ℝ) := fun j ↦ by
        have hj := hst j; rw [ht_eq, hl_decomp] at hj; dsimp [u']; push_cast; linarith
      let d : ℕ := Int.gcd (colGcd W i : ℤ) (betaSum W A B)
      have hd_pos : 0 < d := Int.gcd_pos_iff.mpr (Or.inl (Int.natCast_pos.mpr hg_pos).ne')
      let m : ℤ := (colGcd W i : ℤ) - (colGcd W i : ℤ) * (∑ j : Fin N, u' j) -
        (l : ℤ) * betaSum W A B
      have hdm : (d : ℤ) ∣ m :=
        dvd_sub (dvd_sub (Int.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _))
          (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
      have hs_fSigned : s * (fSigned W A B i : ℝ) = ((m / (d : ℤ) : ℤ) : ℝ) := by
        have hsum_w : (1 : ℝ) = (∑ j : Fin N, (u' j : ℝ)) + s * (alphaSum W i : ℝ) +
            ((l : ℝ) / (colGcd W i : ℝ)) * (betaSum W A B : ℝ) := by
          calc (1 : ℝ) = ∑ j : Fin N, w j := hw1.symm
            _ = ∑ j : Fin N, ((u' j : ℝ) + s * (alphaEntry W i j : ℝ) +
                  ((l : ℝ) / (colGcd W i : ℝ)) * (betaEntry W A B j : ℝ)) :=
                Finset.sum_congr rfl fun j _ ↦ hw_u' j
            _ = _ := by
                simp only [Finset.sum_add_distrib, ← Finset.mul_sum, alphaSum_def, betaSum_def,
                  Int.cast_sum]
        have hmul_g : s * ((alphaSum W i : ℝ) * (colGcd W i : ℝ)) = (m : ℝ) := by
          have h1 := congrArg (fun x : ℝ ↦ x * (colGcd W i : ℝ)) hsum_w
          simp only [one_mul, add_mul, mul_assoc, div_mul_eq_mul_div,
            div_mul_cancel₀ _ hgR] at h1
          have hmR : (m : ℝ) = (colGcd W i : ℝ) - (colGcd W i : ℝ) * (∑ j : Fin N, (u' j : ℝ)) -
              (l : ℝ) * (betaSum W A B : ℝ) := by dsimp [m]; push_cast; rfl
          rw [hmR]; linarith
        apply mul_right_cancel₀ (show (d : ℝ) ≠ 0 by exact_mod_cast hd_pos.ne')
        have hfdR : (fSigned W A B i : ℝ) * (d : ℝ) = (alphaSum W i : ℝ) * (colGcd W i : ℝ) := by
          exact_mod_cast fSigned_mul_gcd W A B i
        have hmdR : ((m / (d : ℤ) : ℤ) : ℝ) * (d : ℝ) = (m : ℝ) := by
          exact_mod_cast Int.ediv_mul_cancel hdm
        rw [mul_assoc, hfdR, hmdR, hmul_g]
      have hs_fAbs : ∃ n : ℤ, s * (fAbs W A B i : ℝ) = (n : ℝ) := by
        rcases Int.natAbs_eq (fSigned W A B i) with hpos | hneg
        · refine ⟨m / (d : ℤ), ?_⟩
          have hfR : (fSigned W A B i : ℝ) = (fAbs W A B i : ℝ) := by
            rw [fAbs_def]; simpa using congrArg (Int.cast : ℤ → ℝ) hpos
          rwa [← hfR]
        · refine ⟨-(m / (d : ℤ)), ?_⟩
          have hfR : (fSigned W A B i : ℝ) = -(fAbs W A B i : ℝ) := by
            rw [fAbs_def]; simpa using congrArg (Int.cast : ℤ → ℝ) hneg
          rw [hfR] at hs_fSigned; push_cast; linarith
      obtain ⟨n, hn⟩ := hs_fAbs
      obtain ⟨k, qk, hk_lt, hk_decomp⟩ := exists_nat_mod_decomp n hf_pos
      have hs_eq : s = (k : ℝ) / (fAbs W A B i : ℝ) + (qk : ℝ) := by
        have hfR : (fAbs W A B i : ℝ) ≠ 0 := by exact_mod_cast hf_pos.ne'
        rw [(eq_div_iff hfR).mpr hn, hk_decomp]
      let u'' : Fin N → ℤ := fun j ↦ u' j + qk * alphaEntry W i j
      let v : Fin N → ℚ := fun j ↦
        ((k : ℚ) * (alphaEntry W i j : ℚ)) / (fAbs W A B i : ℚ) +
          ((l : ℚ) * (betaEntry W A B j : ℚ)) / (colGcd W i : ℚ)
      have hw_eq_tc : ∀ j : Fin N, w j = (testCoord W A B i k l j : ℝ) := fun j ↦ by
        have hwj : w j = (u'' j : ℝ) + (v j : ℝ) := by
          rw [hw_u' j, hs_eq]; dsimp [u'', v]; push_cast; ring
        have hle_q : (-(u'' j) : ℚ) ≤ v j := by
          have : (-(u'' j) : ℝ) ≤ (v j : ℝ) := by
            have := hw0 j; rw [hwj] at this; linarith
          exact_mod_cast this
        have hlt_q : v j < (-(u'' j) : ℚ) + 1 := by
          have : (v j : ℝ) < (-(u'' j) : ℝ) + 1 := by
            have := hw_lt j; rw [hwj] at this; linarith
          exact_mod_cast this
        have hfloor : ⌊v j⌋ = -(u'' j) :=
          Int.floor_eq_iff.mpr ⟨by simpa using hle_q, by simpa using hlt_q⟩
        rw [testCoord_def]
        change w j = ((Int.fract (v j) : ℚ) : ℝ)
        rw [Int.fract, hfloor, hwj]; push_cast; ring
      have hsum_q : (∑ j : Fin N, testCoord W A B i k l j) = 1 := by
        have hR : ((∑ j : Fin N, testCoord W A B i k l j : ℚ) : ℝ) = 1 := by
          rw [Rat.cast_sum]
          exact (Finset.sum_congr rfl fun j _ ↦ (hw_eq_tc j).symm).trans hw1
        exact_mod_cast hR
      have hcrit_kl := hcrit k hk_lt l hl_lt hsum_q
      have hz0R : intCastMap (N - 2) z = intCastMap (N - 2) 0 := by
        rw [map_zero, ← hwx]
        have h1 : ∑ j : Fin N, w j • rayVec M j =
            (1 / (alphaSum W i : ℝ)) • ∑ j : Fin N, (alphaEntry W i j : ℝ) • rayVec M j := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [smul_smul, hw_eq_tc j, hcrit_kl j]; push_cast; congr 1; ring
        rw [h1, sum_alphaEntry_smul_rayVec hW hM i, smul_zero]
      exact (isIntegralLattice_intCastMap (N - 2)).injective hz0R

/-- When `i ∈ s_-` (so `α_i > 0` and `f_i > 0`) and the origin lies in `Δ_i` (equivalently
`α_i^j / α_i ≥ 0` for all `j`), the verbatim criterion with fractional part on the right-hand
side is equivalent to `Δ_i` being mostly empty. -/
theorem isMostlyEmptySimplex_iff_verbatim_of_origin_mem {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    {i : Fin N} (hi : i ∈ sNeg W) (h0 : (0 : Fin (N - 2) → ℝ) ∈ deletedSimplex M i)
    {A B : ℤ} (hAB : A * W 0 i + B * W 1 i = (colGcd W i : ℤ)) :
    IsMostlyEmptySimplex M i ↔ VerbatimProp3Criterion W A B i := by
  have hf_pos : 0 < fSigned W A B i := fSigned_pos_of_mem_sNeg hW A B hi
  have hf_eq : (fAbs W A B i : ℤ) = fSigned W A B i := by
    rw [fAbs_def, Int.natAbs_of_nonneg hf_pos.le]
  have hf_eqQ : (fAbs W A B i : ℚ) = (fSigned W A B i : ℚ) := by exact_mod_cast hf_eq
  have hnonneg : ∀ j : Fin N, 0 ≤ (alphaEntry W i j : ℚ) / (alphaSum W i : ℚ) :=
    (zero_mem_deletedSimplex_iff hW hM i).mp h0
  have hα_ne : (alphaSum W i : ℚ) ≠ 0 := by exact_mod_cast alphaSum_ne_zero hW i
  have hsum_α : ∑ j : Fin N, (alphaEntry W i j : ℚ) / (alphaSum W i : ℚ) = 1 := by
    rw [← Finset.sum_div]
    have hnum : (∑ j : Fin N, (alphaEntry W i j : ℚ)) = (alphaSum W i : ℚ) := by
      rw [alphaSum_def]; push_cast; rfl
    rw [hnum, div_self hα_ne]
  have hfract_rhs : ∀ j : Fin N,
      Int.fract ((alphaEntry W i j : ℚ) / (alphaSum W i : ℚ)) =
        (alphaEntry W i j : ℚ) / (alphaSum W i : ℚ) := fun j ↦ by
    refine Int.fract_eq_self.mpr ⟨hnonneg j, lt_of_le_of_ne
      (hsum_α ▸ Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ j)) fun heq ↦ ?_⟩
    have hother : ∀ k : Fin N, k ≠ j → alphaEntry W i k = 0 := fun k hkj ↦ by
      have hsum_er :
          ∑ r ∈ Finset.univ.erase j, (alphaEntry W i r : ℚ) / (alphaSum W i : ℚ) = 0 := by
        linarith [Finset.add_sum_erase Finset.univ
          (fun r ↦ (alphaEntry W i r : ℚ) / (alphaSum W i : ℚ)) (Finset.mem_univ j)]
      have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hnonneg r).mp hsum_er k
        (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
      exact_mod_cast (div_eq_zero_iff.mp hk0).resolve_right hα_ne
    have hαj : alphaEntry W i j = alphaSum W i := by exact_mod_cast (div_eq_one_iff_eq hα_ne).mp heq
    have hrel := sum_alphaEntry_smul_row hW hM i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      Finset.sum_eq_zero fun k hk ↦ by rw [hother k (Finset.mem_erase.mp hk).1, zero_smul],
      add_zero, hαj] at hrel
    have hMj0 : M j = 0 := by
      ext c
      exact (mul_eq_zero.mp (congrFun hrel c)).resolve_left (alphaSum_ne_zero hW i)
    obtain ⟨f, hf⟩ := TauCeti.isPrimitive_def.mp (hW.isPrimitive_row hM j)
    rw [hMj0, map_zero] at hf
    exact zero_ne_one hf
  rw [isMostlyEmptySimplex_iff_criterion hW hM i hAB, verbatimProp3Criterion_iff]
  constructor
  · intro h k hk0 hkf l hl0 hlg hsum j
    have hkn : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
    have hln : (l.toNat : ℤ) = l := Int.toNat_of_nonneg hl0
    have htc : ∀ r : Fin N,
        Int.fract (((k : ℚ) * (alphaEntry W i r : ℚ)) / (fSigned W A B i : ℚ) +
          ((l : ℚ) * (betaEntry W A B r : ℚ)) / (colGcd W i : ℚ)) =
        testCoord W A B i k.toNat l.toNat r := fun r ↦ by
      rw [testCoord_def, hf_eqQ,
        show (k.toNat : ℚ) = (k : ℚ) by exact_mod_cast hkn,
        show (l.toNat : ℚ) = (l : ℚ) by exact_mod_cast hln]
    simp_rw [htc] at hsum ⊢
    rw [hfract_rhs j]
    exact h k.toNat (by exact_mod_cast show (k.toNat : ℤ) < (fAbs W A B i : ℤ) by omega)
      l.toNat (by exact_mod_cast show (l.toNat : ℤ) < (colGcd W i : ℤ) by omega) hsum j
  · intro h k hk l hl hsum j
    have htc : ∀ r : Fin N,
        testCoord W A B i k l r =
        Int.fract ((((k : ℤ) : ℚ) * (alphaEntry W i r : ℚ)) / (fSigned W A B i : ℚ) +
          (((l : ℤ) : ℚ) * (betaEntry W A B r : ℚ)) / (colGcd W i : ℚ)) := fun r ↦ by
      rw [testCoord_def, hf_eqQ]; simp
    simp_rw [htc] at hsum ⊢
    rw [← hfract_rhs j]
    exact h k (Int.natCast_nonneg k) (by rw [← hf_eq]; exact_mod_cast hk)
      l (Int.natCast_nonneg l) (by exact_mod_cast hl) hsum j

end Criterion

/-! ### 4. Computable terminality decision algorithm -/

section Algorithm

variable {N : ℕ}

/-- Computably test whether the omitted-vertex simplex `Δ_i` is mostly empty using the Bézout
coefficients `Int.gcdA` and `Int.gcdB` and the repaired fractional-part criterion. -/
def testSimplex (W : Matrix (Fin 2) (Fin N) ℤ) (i : Fin N) : Bool :=
  let A := Int.gcdA (W 0 i) (W 1 i)
  let B := Int.gcdB (W 0 i) (W 1 i)
  (List.range (fAbs W A B i)).all fun k ↦
    (List.range (colGcd W i)).all fun l ↦
      if (∑ j : Fin N, testCoord W A B i k l j) = 1 then
        (List.finRange N).all fun j ↦
          decide (testCoord W A B i k l j = (alphaEntry W i j : ℚ) / (alphaSum W i : ℚ))
      else true

theorem testSimplex_def (W : Matrix (Fin 2) (Fin N) ℤ) (i : Fin N) :
    testSimplex W i =
      let A := Int.gcdA (W 0 i) (W 1 i)
      let B := Int.gcdB (W 0 i) (W 1 i)
      (List.range (fAbs W A B i)).all fun k ↦
        (List.range (colGcd W i)).all fun l ↦
          if (∑ j : Fin N, testCoord W A B i k l j) = 1 then
            (List.finRange N).all fun j ↦
              decide (testCoord W A B i k l j = (alphaEntry W i j : ℚ) / (alphaSum W i : ℚ))
          else true := by rfl

/-- Choose the smaller of the two sides `s_+` and `s_-` (breaking ties in favor of `s_+`). -/
def chooseSide (W : Matrix (Fin 2) (Fin N) ℤ) : Finset (Fin N) :=
  if (sPos W).card ≤ (sNeg W).card then sPos W else sNeg W

theorem chooseSide_def (W : Matrix (Fin 2) (Fin N) ℤ) :
    chooseSide W = if (sPos W).card ≤ (sNeg W).card then sPos W else sNeg W := by rfl

/-- Computable decision procedure testing whether the fan polytope determined by `W` is mostly
empty (equivalently, whether the corresponding toric Fano variety has terminal singularities). -/
def testTerminality (W : Matrix (Fin 2) (Fin N) ℤ) : Bool :=
  decide (∀ i ∈ chooseSide W, testSimplex W i = true)

theorem testTerminality_def (W : Matrix (Fin 2) (Fin N) ℤ) :
    testTerminality W = decide (∀ i ∈ chooseSide W, testSimplex W i = true) := by rfl

/-- Soundness and completeness of `testSimplex` for each omitted-vertex simplex `Δ_i`. -/
theorem testSimplex_eq_true_iff {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    (i : Fin N) : testSimplex W i = true ↔ IsMostlyEmptySimplex M i := by
  have hAB : Int.gcdA (W 0 i) (W 1 i) * W 0 i + Int.gcdB (W 0 i) (W 1 i) * W 1 i =
      (colGcd W i : ℤ) := by
    rw [colGcd_def]; linarith [Int.gcd_eq_gcd_ab (W 0 i) (W 1 i)]
  rw [isMostlyEmptySimplex_iff_criterion hW hM i hAB, testSimplex_def]
  simp only [List.all_eq_true, List.mem_range]
  refine forall_congr' fun k ↦ imp_congr_right fun _ ↦ forall_congr' fun l ↦
    imp_congr_right fun _ ↦ ?_
  split_ifs with hsum <;> simp [hsum]

/-- Soundness and completeness of the computable terminality algorithm: `testTerminality W = true`
if and only if the fan polytope `P` of any kernel basis `M` for `W` is mostly empty. -/
theorem testTerminality_eq_true_iff_isMostlyEmptyPolytope {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M) :
    testTerminality W = true ↔ IsMostlyEmptyPolytope M := by
  rw [testTerminality_def, decide_eq_true_eq, chooseSide_def]
  split_ifs
  · rw [isMostlyEmptyPolytope_iff_forall_sPos hW hM]
    exact forall_congr' fun i ↦ imp_congr_right fun _ ↦ testSimplex_eq_true_iff hW hM i
  · rw [isMostlyEmptyPolytope_iff_forall_sNeg hW hM]
    exact forall_congr' fun i ↦ imp_congr_right fun _ ↦ testSimplex_eq_true_iff hW hM i

end Algorithm

/-! ### 5. Verbatim algorithm predicate, verified counterexamples, and positive witness -/

section CounterexamplesAndWitnesses

variable {N : ℕ}

/-- The verbatim algorithm predicate checking `VerbatimProp3Criterion` on every index `i` in the
smaller side `chooseSide W`. -/
def VerbatimAlgorithm1 (W : Matrix (Fin 2) (Fin N) ℤ) : Prop :=
  ∀ i ∈ chooseSide W,
    VerbatimProp3Criterion W (Int.gcdA (W 0 i) (W 1 i)) (Int.gcdB (W 0 i) (W 1 i)) i

theorem verbatimAlgorithm1_iff (W : Matrix (Fin 2) (Fin N) ℤ) :
    VerbatimAlgorithm1 W ↔
      ∀ i ∈ chooseSide W,
        VerbatimProp3Criterion W (Int.gcdA (W 0 i) (W 1 i)) (Int.gcdB (W 0 i) (W 1 i)) i := by
  rfl

private theorem wellFormed_of_minor_dvd {W : Matrix (Fin 2) (Fin N) ℤ}
    (h : ∀ k : Fin N, ∃ p₁ q₁ p₂ q₂ : Fin N,
      p₁ ≠ k ∧ q₁ ≠ k ∧ p₂ ≠ k ∧ q₂ ≠ k ∧
        Nat.gcd (minor2 W p₁ q₁).natAbs (minor2 W p₂ q₂).natAbs = 1) :
    IsWellFormedWeight W := by
  rw [isWellFormedWeight_def]
  intro k
  obtain ⟨p₁, q₁, p₂, q₂, hp₁, hq₁, hp₂, hq₂, hgcd⟩ := h k
  set g := (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≠ k ∧ p.2 ≠ k).gcd
    fun p ↦ (minor2 W p.1 p.2).natAbs
  have hd1 : g ∣ (minor2 W p₁ q₁).natAbs :=
    Finset.gcd_dvd (Finset.mem_filter.mpr ⟨Finset.mem_univ (p₁, q₁), hp₁, hq₁⟩)
  have hd2 : g ∣ (minor2 W p₂ q₂).natAbs :=
    Finset.gcd_dvd (Finset.mem_filter.mpr ⟨Finset.mem_univ (p₂, q₂), hp₂, hq₂⟩)
  exact Nat.eq_one_of_dvd_one (hgcd ▸ Nat.dvd_gcd hd1 hd2)

private theorem fSigned_of_colGcd_eq_one {W : Matrix (Fin 2) (Fin N) ℤ} {i : Fin N}
    (hg : colGcd W i = 1) (A B : ℤ) : fSigned W A B i = alphaSum W i := by
  have h := fSigned_mul_gcd W A B i
  rw [hg] at h
  simp only [Nat.cast_one] at h
  have hgcd : Int.gcd (1 : ℤ) (betaSum W A B) = 1 := by simp [Int.gcd]
  rw [hgcd] at h
  simpa using h

/-! #### Counterexample 1: negative `f_i` on `s_+` -/

/-- Standard-form admissible weight matrix demonstrating negative `f_i` on `s_+`. -/
def W_err1 : Matrix (Fin 2) (Fin 4) ℤ :=
  Matrix.of ![![1, 2, 1, 0], ![0, 1, 1, 1]]

theorem W_err1_def : W_err1 = Matrix.of ![![1, 2, 1, 0], ![0, 1, 1, 1]] := by rfl

/-- Explicit integral kernel basis for `W_err1`. -/
def M_err1 : Matrix (Fin 4) (Fin 2) ℤ :=
  Matrix.of ![![-2, -1], ![1, 0], ![0, 1], ![-1, -1]]

theorem M_err1_def : M_err1 = Matrix.of ![![-2, -1], ![1, 0], ![0, 1], ![-1, -1]] := by rfl

private theorem detColSum_W_err1 :
    detColSum W_err1 0 = 3 ∧ detColSum W_err1 1 = 2 ∧
      detColSum W_err1 2 = -1 ∧ detColSum W_err1 3 = -4 := by
  simp [detColSum_def, sumA_def, sumB_def, W_err1, Fin.sum_univ_four]

theorem isAdmissibleWeight_W_err1 : IsAdmissibleWeight W_err1 := by
  obtain ⟨h0, h1, h2, h3⟩ := detColSum_W_err1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hasStrictlyConvexColumns_iff]
    refine ⟨1, 1, fun j ↦ ?_⟩; fin_cases j <;> norm_num [W_err1]
  · rw [isSimplicialWeight_iff]; intro j; fin_cases j <;> simp [h0, h1, h2, h3]
  · rw [hasPicardRankTwo_iff]
    have hpos : sPos W_err1 = {0, 1} := by ext j; fin_cases j <;> simp [mem_sPos, h0, h1, h2, h3]
    have hneg : sNeg W_err1 = {2, 3} := by ext j; fin_cases j <;> simp [mem_sNeg, h0, h1, h2, h3]
    rw [hpos, hneg]; decide
  · refine wellFormed_of_minor_dvd fun k ↦ ?_
    fin_cases k
    · exact ⟨1, 2, 1, 2, by decide, by decide, by decide, by decide, by simp [minor2_def, W_err1]⟩
    · exact ⟨0, 2, 0, 2, by decide, by decide, by decide, by decide, by simp [minor2_def, W_err1]⟩
    · exact ⟨0, 1, 0, 1, by decide, by decide, by decide, by decide, by simp [minor2_def, W_err1]⟩
    · exact ⟨0, 1, 0, 1, by decide, by decide, by decide, by decide, by simp [minor2_def, W_err1]⟩

theorem isInStandardForm_W_err1 : IsInStandardForm W_err1 where
  pos_cols := by decide
  nonneg_a := fun j ↦ by fin_cases j <;> simp [W_err1]
  nonneg_b := fun j ↦ by fin_cases j <;> simp [W_err1]
  first_b_zero := by simp [W_err1]
  anticlockwise := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [minor2_def, W_err1]
  last_a_lt_b := by simp [W_err1]

theorem isKernelBasis_W_err1_M_err1 : IsKernelBasis W_err1 M_err1 := by
  refine ⟨?_, ?_⟩
  · intro v₁ v₂ hv
    ext c; fin_cases c
    · simpa [M_err1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 1
    · simpa [M_err1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 2
  · ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨v, rfl⟩; ext r
      fin_cases r <;>
        simp [W_err1, M_err1, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
      ring
    · intro hx
      have h0 : x 0 + 2 * x 1 + x 2 = 0 := by
        simpa [W_err1, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hx 0
      have h1 : x 1 + x 2 + x 3 = 0 := by
        simpa [W_err1, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hx 1
      refine ⟨![x 1, x 2], ?_⟩; ext j
      fin_cases j <;> simp [M_err1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith

theorem fSigned_W_err1_one_neg (A B : ℤ) : fSigned W_err1 A B 1 < 0 :=
  fSigned_neg_of_mem_sPos isAdmissibleWeight_W_err1 A B
    ((mem_sPos W_err1 1).mpr (by have := detColSum_W_err1; omega))

theorem verbatimProp3Criterion_W_err1_one (A B : ℤ) : VerbatimProp3Criterion W_err1 A B 1 := by
  rw [verbatimProp3Criterion_iff]
  intro k hk0 hkf
  linarith [fSigned_W_err1_one_neg A B]

theorem not_isMostlyEmptySimplex_M_err1_one : ¬ IsMostlyEmptySimplex M_err1 1 := by
  rw [isMostlyEmptySimplex_iff]
  intro hME
  let z : Fin 2 → ℤ := ![-1, 0]
  have hz_mem : intCastMap 2 z ∈ deletedSimplex M_err1 1 := by
    refine (mem_deletedSimplex_iff M_err1 1 _).mpr
      ⟨![1 / 2, 0, 1 / 2, 0], fun j ↦ by fin_cases j <;> norm_num, by simp,
        by simp [Fin.sum_univ_four]; norm_num, ?_⟩
    ext c; fin_cases c <;> simp [z, M_err1, Fin.sum_univ_four]
  rcases hME z hz_mem with h0 | ⟨j, _, hj⟩
  · have := congrFun h0 0; simp [z] at this
  · fin_cases j
    · have := congrFun hj 0; simp [z, M_err1] at this
    · have := congrFun hj 0; simp [z, M_err1] at this
    · have := congrFun hj 0; simp [z, M_err1] at this
    · have := congrFun hj 1; simp [z, M_err1] at this

/-! #### Counterexample 2: spurious fractional part on the RHS, breaking verbatim Algorithm 1 -/

/-- Standard-form admissible weight matrix whose chosen side `s_-` has all `f_i > 0` and satisfies
`VerbatimAlgorithm1`, yet determines a non-terminal fan polytope. -/
def W_err2 : Matrix (Fin 2) (Fin 5) ℤ :=
  Matrix.of ![![1, 2, 5, 3, 0], ![0, 0, 1, 1, 1]]

theorem W_err2_def : W_err2 = Matrix.of ![![1, 2, 5, 3, 0], ![0, 0, 1, 1, 1]] := by rfl

/-- Explicit integral kernel basis for `W_err2`. -/
def M_err2 : Matrix (Fin 5) (Fin 3) ℤ :=
  Matrix.of ![![-2, -5, -3], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, -1, -1]]

theorem M_err2_def :
    M_err2 = Matrix.of ![![-2, -5, -3], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, -1, -1]] := by rfl

private theorem detColSum_W_err2 :
    detColSum W_err2 0 = 3 ∧ detColSum W_err2 1 = 6 ∧ detColSum W_err2 2 = 4 ∧
      detColSum W_err2 3 = -2 ∧ detColSum W_err2 4 = -11 := by
  simp [detColSum_def, sumA_def, sumB_def, W_err2, Fin.sum_univ_five]

private theorem sPos_W_err2 : sPos W_err2 = {0, 1, 2} := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := detColSum_W_err2
  ext j; fin_cases j <;> simp [mem_sPos, h0, h1, h2, h3, h4]

private theorem sNeg_W_err2 : sNeg W_err2 = {3, 4} := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := detColSum_W_err2
  ext j; fin_cases j <;> simp [mem_sNeg, h0, h1, h2, h3, h4]

theorem isAdmissibleWeight_W_err2 : IsAdmissibleWeight W_err2 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := detColSum_W_err2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hasStrictlyConvexColumns_iff]
    refine ⟨1, 1, fun j ↦ ?_⟩; fin_cases j <;> norm_num [W_err2]
  · rw [isSimplicialWeight_iff]; intro j; fin_cases j <;> simp [h0, h1, h2, h3, h4]
  · rw [hasPicardRankTwo_iff, sPos_W_err2, sNeg_W_err2]; decide
  · refine wellFormed_of_minor_dvd fun k ↦ ?_
    fin_cases k
    · exact ⟨2, 3, 3, 4, by decide, by decide, by decide, by decide, by simp [minor2_def, W_err2]⟩
    · exact ⟨0, 2, 0, 2, by decide, by decide, by decide, by decide, by simp [minor2_def, W_err2]⟩
    · exact ⟨0, 3, 0, 3, by decide, by decide, by decide, by decide, by simp [minor2_def, W_err2]⟩
    · exact ⟨0, 2, 0, 2, by decide, by decide, by decide, by decide, by simp [minor2_def, W_err2]⟩
    · exact ⟨0, 2, 0, 2, by decide, by decide, by decide, by decide, by simp [minor2_def, W_err2]⟩

theorem isInStandardForm_W_err2 : IsInStandardForm W_err2 where
  pos_cols := by decide
  nonneg_a := fun j ↦ by fin_cases j <;> simp [W_err2]
  nonneg_b := fun j ↦ by fin_cases j <;> simp [W_err2]
  first_b_zero := by simp [W_err2]
  anticlockwise := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [minor2_def, W_err2]
  last_a_lt_b := by simp [W_err2]

theorem isKernelBasis_W_err2_M_err2 : IsKernelBasis W_err2 M_err2 := by
  refine ⟨?_, ?_⟩
  · intro v₁ v₂ hv
    ext c; fin_cases c
    · simpa [M_err2, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv 1
    · simpa [M_err2, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv 2
    · simpa [M_err2, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv 3
  · ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨v, rfl⟩; ext r
      fin_cases r <;>
        simp [W_err2, M_err2, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three] <;>
        ring
    · intro hx
      have h0 : x 0 + 2 * x 1 + 5 * x 2 + 3 * x 3 = 0 := by
        simpa [W_err2, Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congrFun hx 0
      have h1 : x 2 + x 3 + x 4 = 0 := by
        simpa [W_err2, Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congrFun hx 1
      refine ⟨![x 1, x 2, x 3], ?_⟩; ext j
      fin_cases j <;> simp [M_err2, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> linarith

theorem chooseSide_W_err2_eq_sNeg : chooseSide W_err2 = sNeg W_err2 := by
  rw [chooseSide_def, sPos_W_err2, sNeg_W_err2]; decide

theorem fSigned_W_err2_chooseSide_pos :
    ∀ i ∈ chooseSide W_err2,
      0 < fSigned W_err2 (Int.gcdA (W_err2 0 i) (W_err2 1 i))
        (Int.gcdB (W_err2 0 i) (W_err2 1 i)) i := by
  intro i hi
  rw [chooseSide_W_err2_eq_sNeg] at hi
  exact fSigned_pos_of_mem_sNeg isAdmissibleWeight_W_err2 _ _ hi

theorem verbatimAlgorithm1_W_err2 : VerbatimAlgorithm1 W_err2 := by
  rw [verbatimAlgorithm1_iff, chooseSide_W_err2_eq_sNeg, sNeg_W_err2]
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · rw [verbatimProp3Criterion_iff]
    have hg : colGcd W_err2 3 = 1 := by simp [colGcd_def, W_err2]
    have hα : alphaSum W_err2 3 = 2 := by
      rw [alphaSum_def]; simp only [alphaEntry_def, hg]; simp [W_err2, Fin.sum_univ_five]
    have hf : fSigned W_err2 (Int.gcdA (W_err2 0 3) (W_err2 1 3))
        (Int.gcdB (W_err2 0 3) (W_err2 1 3)) 3 = 2 := by
      rw [fSigned_of_colGcd_eq_one hg, hα]
    intro k hk0 hkf l hl0 hlg hsum j
    rw [hg] at hlg; rw [hf] at hkf
    have hl : l = 0 := by omega
    subst hl
    simp only [hf, hg, alphaEntry_def] at hsum ⊢
    rw [hα]
    interval_cases k
    · simp at hsum
    · simp
  · rw [verbatimProp3Criterion_iff]
    have hg : colGcd W_err2 4 = 1 := by simp [colGcd_def, W_err2]
    have hα : alphaSum W_err2 4 = 11 := by
      rw [alphaSum_def]; simp only [alphaEntry_def, hg]; simp [W_err2, Fin.sum_univ_five]
    have hf : fSigned W_err2 (Int.gcdA (W_err2 0 4) (W_err2 1 4))
        (Int.gcdB (W_err2 0 4) (W_err2 1 4)) 4 = 11 := by
      rw [fSigned_of_colGcd_eq_one hg, hα]
    intro k hk0 hkf l hl0 hlg hsum j
    rw [hg] at hlg; rw [hf] at hkf
    have hl : l = 0 := by omega
    subst hl
    simp only [hf, hg, alphaEntry_def] at hsum ⊢
    rw [hα]
    interval_cases k
    · simp at hsum
    · simp
    all_goals (simp [Fin.sum_univ_five, W_err2] at hsum; norm_num at hsum)

theorem not_isMostlyEmptySimplex_M_err2_three : ¬ IsMostlyEmptySimplex M_err2 3 := by
  rw [isMostlyEmptySimplex_iff]
  intro hME
  let z : Fin 3 → ℤ := ![-1, -3, -2]
  have hz_mem : intCastMap 3 z ∈ deletedSimplex M_err2 3 := by
    refine (mem_deletedSimplex_iff M_err2 3 _).mpr
      ⟨![1 / 2, 0, 0, 0, 1 / 2], fun j ↦ by fin_cases j <;> norm_num, by simp,
        by simp [Fin.sum_univ_five]; norm_num, ?_⟩
    ext c; fin_cases c <;> simp [z, M_err2, Fin.sum_univ_five] <;> norm_num
  rcases hME z hz_mem with h0 | ⟨j, _, hj⟩
  · have := congrFun h0 0; simp [z] at this
  · fin_cases j <;> (have := congrFun hj 0; simp [z, M_err2] at this)

theorem not_isMostlyEmptyPolytope_M_err2 : ¬ IsMostlyEmptyPolytope M_err2 := by
  rw [isMostlyEmptyPolytope_iff_forall_sNeg isAdmissibleWeight_W_err2 isKernelBasis_W_err2_M_err2]
  exact fun h ↦ not_isMostlyEmptySimplex_M_err2_three (h 3 (by rw [sNeg_W_err2]; decide))

theorem testTerminality_W_err2_eq_false : testTerminality W_err2 = false := by
  rw [Bool.eq_false_iff]
  intro h
  exact not_isMostlyEmptyPolytope_M_err2
    ((testTerminality_eq_true_iff_isMostlyEmptyPolytope isAdmissibleWeight_W_err2
      isKernelBasis_W_err2_M_err2).mp h)

/-! #### Positive non-vacuity witness: `ℙ² × ℙ²` -/

/-- Standard-form admissible weight matrix of the smooth terminal toric Fano fourfold `ℙ² × ℙ²`. -/
def W_p2p2 : Matrix (Fin 2) (Fin 6) ℤ :=
  Matrix.of ![![1, 1, 1, 0, 0, 0], ![0, 0, 0, 1, 1, 1]]

theorem W_p2p2_def : W_p2p2 = Matrix.of ![![1, 1, 1, 0, 0, 0], ![0, 0, 0, 1, 1, 1]] := by rfl

/-- Explicit integral kernel basis for `W_p2p2`. -/
def M_p2p2 : Matrix (Fin 6) (Fin 4) ℤ :=
  Matrix.of
    ![![-1, -1, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, -1, -1]]

theorem M_p2p2_def :
    M_p2p2 = Matrix.of
      ![![-1, -1, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0],
        ![0, 0, 0, 1], ![0, 0, -1, -1]] := by rfl

private theorem detColSum_W_p2p2 :
    detColSum W_p2p2 0 = 3 ∧ detColSum W_p2p2 1 = 3 ∧ detColSum W_p2p2 2 = 3 ∧
      detColSum W_p2p2 3 = -3 ∧ detColSum W_p2p2 4 = -3 ∧ detColSum W_p2p2 5 = -3 := by
  simp [detColSum_def, sumA_def, sumB_def, W_p2p2, Fin.sum_univ_six]

private theorem sPos_W_p2p2 : sPos W_p2p2 = {0, 1, 2} := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := detColSum_W_p2p2
  ext j; fin_cases j <;> simp [mem_sPos, h0, h1, h2, h3, h4, h5]

private theorem sNeg_W_p2p2 : sNeg W_p2p2 = {3, 4, 5} := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := detColSum_W_p2p2
  ext j; fin_cases j <;> simp [mem_sNeg, h0, h1, h2, h3, h4, h5]

theorem isAdmissibleWeight_W_p2p2 : IsAdmissibleWeight W_p2p2 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := detColSum_W_p2p2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hasStrictlyConvexColumns_iff]
    refine ⟨1, 1, fun j ↦ ?_⟩; fin_cases j <;> simp [W_p2p2]
  · rw [isSimplicialWeight_iff]; intro j; fin_cases j <;> simp [h0, h1, h2, h3, h4, h5]
  · rw [hasPicardRankTwo_iff, sPos_W_p2p2, sNeg_W_p2p2]; decide
  · refine wellFormed_of_minor_dvd fun k ↦ ?_
    fin_cases k
    · exact ⟨1, 3, 1, 3, by decide, by decide, by decide, by decide, by simp [minor2_def, W_p2p2]⟩
    · exact ⟨0, 3, 0, 3, by decide, by decide, by decide, by decide, by simp [minor2_def, W_p2p2]⟩
    · exact ⟨0, 3, 0, 3, by decide, by decide, by decide, by decide, by simp [minor2_def, W_p2p2]⟩
    · exact ⟨0, 4, 0, 4, by decide, by decide, by decide, by decide, by simp [minor2_def, W_p2p2]⟩
    · exact ⟨0, 3, 0, 3, by decide, by decide, by decide, by decide, by simp [minor2_def, W_p2p2]⟩
    · exact ⟨0, 3, 0, 3, by decide, by decide, by decide, by decide, by simp [minor2_def, W_p2p2]⟩

theorem isInStandardForm_W_p2p2 : IsInStandardForm W_p2p2 where
  pos_cols := by decide
  nonneg_a := fun j ↦ by fin_cases j <;> simp [W_p2p2]
  nonneg_b := fun j ↦ by fin_cases j <;> simp [W_p2p2]
  first_b_zero := by simp [W_p2p2]
  anticlockwise := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [minor2_def, W_p2p2]
  last_a_lt_b := by simp [W_p2p2]

theorem isKernelBasis_W_p2p2_M_p2p2 : IsKernelBasis W_p2p2 M_p2p2 := by
  refine ⟨?_, ?_⟩
  · intro v₁ v₂ hv
    ext c; fin_cases c
    · simpa [M_p2p2, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hv 1
    · simpa [M_p2p2, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hv 2
    · simpa [M_p2p2, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hv 3
    · simpa [M_p2p2, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hv 4
  · ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨v, rfl⟩; ext r
      fin_cases r <;>
        simp [W_p2p2, M_p2p2, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_four]
      ring
    · intro hx
      have h0 : x 0 + x 1 + x 2 = 0 := by
        simpa [W_p2p2, Matrix.mulVec, dotProduct, Fin.sum_univ_six] using congrFun hx 0
      have h1 : x 3 + x 4 + x 5 = 0 := by
        simpa [W_p2p2, Matrix.mulVec, dotProduct, Fin.sum_univ_six] using congrFun hx 1
      refine ⟨![x 1, x 2, x 3, x 4], ?_⟩; ext j
      fin_cases j <;> simp [M_p2p2, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> linarith

theorem testTerminality_W_p2p2_eq_true : testTerminality W_p2p2 = true := by
  rw [testTerminality_def, decide_eq_true_eq, chooseSide_def, sPos_W_p2p2, sNeg_W_p2p2]
  simp only [show ({0, 1, 2} : Finset (Fin 6)).card ≤ ({3, 4, 5} : Finset (Fin 6)).card by decide,
    ite_true]
  intro i hi
  rw [testSimplex_def]
  simp only [List.all_eq_true, List.mem_range]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  have hg : colGcd W_p2p2 i = 1 := by rcases hi with rfl | rfl | rfl <;> simp [colGcd_def, W_p2p2]
  have hα : alphaSum W_p2p2 i = -3 := by
    rw [alphaSum_def]; simp only [alphaEntry_def, hg]
    rcases hi with rfl | rfl | rfl <;> simp [W_p2p2, Fin.sum_univ_six]
  have hf : fAbs W_p2p2 (Int.gcdA (W_p2p2 0 i) (W_p2p2 1 i))
      (Int.gcdB (W_p2p2 0 i) (W_p2p2 1 i)) i = 3 := by
    rw [fAbs_def, fSigned_of_colGcd_eq_one hg, hα]; rfl
  intro k hk l hl
  rw [hg] at hl; rw [hf] at hk
  have hl0 : l = 0 := by omega
  subst hl0
  split_ifs with hsum
  · simp only [List.all_eq_true, List.mem_finRange, forall_true_left, decide_eq_true_eq]
    intro j
    simp only [testCoord_def, hf, hg, alphaEntry_def] at hsum ⊢
    rw [hα]
    rcases hi with rfl | rfl | rfl
    all_goals
      interval_cases k
      · simp at hsum
      · simp [W_p2p2, Fin.sum_univ_six] at hsum; norm_num at hsum
      · fin_cases j <;> simp [W_p2p2] <;> norm_num
  · rfl

theorem isMostlyEmptyPolytope_M_p2p2 : IsMostlyEmptyPolytope M_p2p2 :=
  (testTerminality_eq_true_iff_isMostlyEmptyPolytope isAdmissibleWeight_W_p2p2
    isKernelBasis_W_p2p2_M_p2p2).mp testTerminality_W_p2p2_eq_true

end CounterexamplesAndWitnesses

end Papers.arxiv_2310_20458
