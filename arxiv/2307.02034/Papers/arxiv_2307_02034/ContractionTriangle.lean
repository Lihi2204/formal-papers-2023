/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Bourin, Eun-Young Lee,
   "Diagonal and off-diagonal blocks of positive definite partitioned matrices",
   arXiv:2307.02034, https://arxiv.org/abs/2307.02034, DOI:
   https://doi.org/10.1016/j.laa.2023.12.012. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.UnitaryPolar
public import PaperLib.Analysis.Matrix.WeakLogMajorization

import Papers.arxiv_2307_02034.NormalSchurProducts
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Contraction Triangle Inequalities and Odd-`k` Optimality Conjecture (Section 4, Part 2)

Formalization of the triangle inequalities for contractions (`\ref{cortriangle}`,
Abstract `\eqref{abs2}`, `\eqref{twocont}`), the `Fin 3` referee example `\eqref{exref}`,
the even-$k$ optimality proof, and the odd-$k$ optimality conjecture of Bourin–Lee, *Diagonal and
off-diagonal blocks of positive definite partitioned matrices*
(`main.tex`, lines 67–73, 179–183, and 605–664), over
`[RCLike 𝕜]`:

1. Contraction triangle inequalities (`\ref{cortriangle}`, `\eqref{abs2}`, `\eqref{twocont}`),
   the `Fin 3` referee example `\eqref{exref}`, and even-$k$ optimality for $k > 1$, $|n| \ge 3$.
2. Odd-$k$ optimality conjecture (lines 72 and 663) stated as a `Prop` predicate under standard
   Lean axioms, together with unconditional equivalences, even-$k$ proof, $k = 1$ refutation, and
   unconditional $1/2$ lower bound for $k = 3$.
3. Joint non-diagonal, pairwise non-commuting `Fin 3` witness for all Section 4 results.

## Main declarations

- `Papers.arxiv_2307_02034.IsHermitian.abs_sum_le_card_div_four_add_sum_abs`,
  `Papers.arxiv_2307_02034.abs_sum_le_card_div_four_add_sum_abs`,
  `Papers.arxiv_2307_02034.abs_sum_fin_le_div_four_add_sum_abs`,
  `Papers.arxiv_2307_02034.abs_add_add_le_three_quarters_add_sum_abs`,
  `Papers.arxiv_2307_02034.abs_add_le_half_add_sum_abs`,
  `Papers.arxiv_2307_02034.fin_three_referee_example`,
  `Papers.arxiv_2307_02034.not_abs_sum_fin_le_of_even_lt_div_four`.
- `Papers.arxiv_2307_02034.IsOptimalContractionTriangleConst`,
  `Papers.arxiv_2307_02034.isOptimalContractionTriangleConst_def`,
  `Papers.arxiv_2307_02034.OddContractionTriangleConjecture`,
  `Papers.arxiv_2307_02034.oddContractionTriangleConjecture_def`,
  `Papers.arxiv_2307_02034.ThreeContractionsOptimalConjecture`,
  `Papers.arxiv_2307_02034.threeContractionsOptimalConjecture_def`,
  `Papers.arxiv_2307_02034.isOptimalContractionTriangleConst_iff_eventually`,
  `Papers.arxiv_2307_02034.threeContractionsOptimalConjecture_iff_triple`,
  `Papers.arxiv_2307_02034.oddContractionTriangleConjecture_implies_three`,
  `Papers.arxiv_2307_02034.isOptimalContractionTriangleConst_of_even`,
  `Papers.arxiv_2307_02034.not_isOptimalContractionTriangleConst_one`,
  `Papers.arxiv_2307_02034.exists_three_contractions_lt_half_counterexample`.
- `Papers.arxiv_2307_02034.exists_nondiagonal_noncommuting_section4_witness_fin_three`.

## Source correspondence

Corresponds to `main.tex`, lines 67–73, 179–183, and 605–664.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Set Topology
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2307_02034

open Matrix

/-! ### Private Block and Submatrix Helpers -/
section PrivateHelpers
variable {𝕜 n : Type*} [RCLike 𝕜]

private lemma posSemidef_fromBlocks_zero_offdiag {m : Type*} [Finite n] [Finite m]
    {A : Matrix n n 𝕜} {B : Matrix m m 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  classical
  have := Fintype.ofFinite n; have := Fintype.ofFinite m
  have hHerm : (Matrix.fromBlocks A 0 0 B).IsHermitian := by
    ext (i | i) (j | j) <;> simp [conjTranspose_apply, hA.isHermitian.apply, hB.isHermitian.apply]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun w ↦ ?_
  rw [fromBlocks_mulVec, dotProduct_block]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero, zero_add]
  exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hB.dotProduct_mulVec_nonneg _)

private lemma rank_outer_unit_eq_one [Fintype n] (u : Matrix n Unit 𝕜) {i : n}
    (hi : (u * uᴴ) i i ≠ 0) : (u * uᴴ).rank = 1 := by
  classical
  refine le_antisymm
    ((Matrix.rank_mul_le_left u uᴴ).trans (by simpa using u.rank_le_card_width)) ?_
  rw [le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨⟨fun _ ↦ i, fun x y _ ↦ Subsingleton.elim x y⟩,
    ⟨fun _ ↦ i, fun x y _ ↦ Subsingleton.elim x y⟩, ?_⟩
  rw [Matrix.det_fin_one, Matrix.submatrix_apply]; exact hi

private lemma l2_opNorm_fromBlocks_zero_offdiag_le_one [Fintype n] [DecidableEq n]
    {Z : Matrix n n 𝕜} (hZ : ‖Z‖ ≤ 1) :
    ‖(Matrix.fromBlocks 0 Z Zᴴ 0 : Matrix (n ⊕ n) (n ⊕ n) 𝕜)‖ ≤ 1 := by
  have hZh : ‖Zᴴ‖ ≤ 1 := by simpa only [← star_eq_conjTranspose, norm_star] using hZ
  have hle_Z : CFC.abs Z ≤ 1 := (posSemidef_abs Z).l2_opNorm_le_one_iff.mp (by rwa [norm_abs])
  have hle_Zh : CFC.abs Zᴴ ≤ 1 := (posSemidef_abs Zᴴ).l2_opNorm_le_one_iff.mp (by rwa [norm_abs])
  have habs_blk : CFC.abs (Matrix.fromBlocks 0 Z Zᴴ 0) =
      Matrix.fromBlocks (CFC.abs Zᴴ) 0 0 (CFC.abs Z) := by
    have hD_psd := posSemidef_fromBlocks_zero_offdiag (posSemidef_abs Zᴴ) (posSemidef_abs Z)
    have hD_sq :
        Matrix.fromBlocks (CFC.abs Zᴴ) 0 0 (CFC.abs Z) *
            Matrix.fromBlocks (CFC.abs Zᴴ) 0 0 (CFC.abs Z) =
          (Matrix.fromBlocks 0 Z Zᴴ 0)ᴴ * Matrix.fromBlocks 0 Z Zᴴ 0 := by
      have hBh : (Matrix.fromBlocks 0 Z Zᴴ 0 : Matrix (n ⊕ n) (n ⊕ n) 𝕜)ᴴ =
          Matrix.fromBlocks 0 Z Zᴴ 0 := by simp [fromBlocks_conjTranspose]
      rw [hBh, fromBlocks_multiply, fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.abs_mul_self,
        conjTranspose_conjTranspose]
    exact (hD_psd.eq_abs_of_mul_self_eq hD_sq).symm
  have hsub_psd : (1 - CFC.abs (Matrix.fromBlocks 0 Z Zᴴ 0)).PosSemidef := by
    rw [habs_blk]
    have hdiff : (1 : Matrix (n ⊕ n) (n ⊕ n) 𝕜) -
        Matrix.fromBlocks (CFC.abs Zᴴ) 0 0 (CFC.abs Z) =
        Matrix.fromBlocks (1 - CFC.abs Zᴴ) 0 0 (1 - CFC.abs Z) := by
      ext (i | i) (j | j) <;> simp [Matrix.one_apply]
    have hZ_psd : (1 - CFC.abs Z).PosSemidef := Matrix.le_iff.mp hle_Z
    have hZh_psd : (1 - CFC.abs Zᴴ).PosSemidef := Matrix.le_iff.mp hle_Zh
    exact hdiff ▸ posSemidef_fromBlocks_zero_offdiag hZh_psd hZ_psd
  rw [← norm_abs]; exact (posSemidef_abs _).l2_opNorm_le_one_iff.mpr (Matrix.le_iff.mpr hsub_psd)

private lemma l2_opNorm_submatrix_fromBlocks_zero_le_one [Fintype n] [DecidableEq n]
    {m : Type*} [Finite m] {p : Type*} [Fintype p] [DecidableEq p]
    (e : p ≃ n ⊕ m) {M : Matrix n n 𝕜} (hM : ‖M‖ ≤ 1) :
    ‖(Matrix.fromBlocks M 0 0 (0 : Matrix m m 𝕜)).submatrix e e‖ ≤ 1 := by
  classical
  have := Fintype.ofFinite m
  have hle_M : CFC.abs M ≤ 1 := (posSemidef_abs M).l2_opNorm_le_one_iff.mp (by rwa [norm_abs])
  have hB_psd := posSemidef_fromBlocks_zero_offdiag (Matrix.le_iff.mp hle_M)
    (PosSemidef.one (n := m) (R := 𝕜))
  have habs_sub : CFC.abs ((Matrix.fromBlocks M 0 0 (0 : Matrix m m 𝕜)).submatrix e e) =
      (Matrix.fromBlocks (CFC.abs M) 0 0 (0 : Matrix m m 𝕜)).submatrix e e := by
    have hsub_psd :=
      (posSemidef_fromBlocks_zero_offdiag (posSemidef_abs M) (PosSemidef.zero (n := m))).submatrix e
    have hsq :
        (Matrix.fromBlocks (CFC.abs M) 0 0 (0 : Matrix m m 𝕜)).submatrix e e *
            (Matrix.fromBlocks (CFC.abs M) 0 0 (0 : Matrix m m 𝕜)).submatrix e e =
          ((Matrix.fromBlocks M 0 0 (0 : Matrix m m 𝕜)).submatrix e e)ᴴ *
            (Matrix.fromBlocks M 0 0 (0 : Matrix m m 𝕜)).submatrix e e := by
      rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
      congr 1; simp [fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.abs_mul_self]
    exact (hsub_psd.eq_abs_of_mul_self_eq hsq).symm
  have hsub_psd :
      (1 - CFC.abs ((Matrix.fromBlocks M 0 0 (0 : Matrix m m 𝕜)).submatrix e e)).PosSemidef := by
    rw [habs_sub]
    have h1e : (1 : Matrix p p 𝕜) =
        (Matrix.fromBlocks (1 : Matrix n n 𝕜) 0 0 (1 : Matrix m m 𝕜)).submatrix e e := by
      rw [fromBlocks_one, submatrix_one_equiv]
    rw [h1e]
    have hdiff :
        (Matrix.fromBlocks (1 : Matrix n n 𝕜) 0 0 (1 : Matrix m m 𝕜)).submatrix e e -
          (Matrix.fromBlocks (CFC.abs M) 0 0 (0 : Matrix m m 𝕜)).submatrix e e =
          (Matrix.fromBlocks (1 - CFC.abs M) 0 0 (1 : Matrix m m 𝕜)).submatrix e e := by
      change (Matrix.fromBlocks (1 : Matrix n n 𝕜) 0 0 (1 : Matrix m m 𝕜) -
        Matrix.fromBlocks (CFC.abs M) 0 0 (0 : Matrix m m 𝕜)).submatrix e e = _
      congr 1; ext (i | i) (j | j) <;> simp [Matrix.one_apply]
    exact hdiff ▸ hB_psd.submatrix e
  rw [← norm_abs]; exact (posSemidef_abs _).l2_opNorm_le_one_iff.mpr (Matrix.le_iff.mpr hsub_psd)

private lemma sum_submatrix_fromBlocks_zero {m p ι : Type*} [Fintype ι]
    (e : p ≃ n ⊕ m) (F : ι → Matrix n n 𝕜) :
    ∑ j : ι, (Matrix.fromBlocks (F j) 0 0 (0 : Matrix m m 𝕜)).submatrix e e =
      (Matrix.fromBlocks (∑ j : ι, F j) 0 0 (0 : Matrix m m 𝕜)).submatrix e e := by
  ext i l; dsimp
  rcases h1 : e i with a | a <;> rcases h2 : e l with b | b <;> simp [Matrix.sum_apply, h1, h2]

private lemma submatrix_fromBlocks_inl_le [Finite n] [DecidableEq n]
    {m p : Type*} [Finite p] [DecidableEq p]
    (e : p ≃ n ⊕ m) {c : ℝ} {X Y Z : Matrix n n 𝕜}
    (hle :
      (Matrix.fromBlocks X 0 0 (0 : Matrix m m 𝕜)).submatrix e e ≤
        c • (1 : Matrix p p 𝕜) + (Matrix.fromBlocks Y 0 0 (0 : Matrix m m 𝕜)).submatrix e e)
    (hZ : Y = Z) : X ≤ c • (1 : Matrix n n 𝕜) + Z := by
  classical
  have := Fintype.ofFinite n
  have := Fintype.ofFinite p
  subst hZ; rw [Matrix.le_iff] at hle ⊢
  have heq :
      (c • (1 : Matrix p p 𝕜) +
          (Matrix.fromBlocks Y 0 0 (0 : Matrix m m 𝕜)).submatrix e e -
          (Matrix.fromBlocks X 0 0 (0 : Matrix m m 𝕜)).submatrix e e).submatrix
        (e.symm ∘ Sum.inl) (e.symm ∘ Sum.inl) =
        c • (1 : Matrix n n 𝕜) + Y - X := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    ext i j; simp [Matrix.one_apply, Function.comp_def, (e.symm.injective).eq_iff]
  exact heq ▸ hle.submatrix (e.symm ∘ Sum.inl)
end PrivateHelpers

/-! ### Section 4 (Part 4): Triangle Inequalities for Contractions -/
section ContractionTriangle
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Corollary `\ref{cortriangle}` (Hermitian contractions)**: for any finite family
`A : ι → Matrix n n 𝕜` of Hermitian contractions (`∀ j, (A j).IsHermitian` and `∀ j, ‖A j‖ ≤ 1`),
`CFC.abs (∑ j, A j) ≤ ((Fintype.card ι : ℝ) / 4) • (1 : Matrix n n 𝕜) + ∑ j, CFC.abs (A j)`. -/
theorem IsHermitian.abs_sum_le_card_div_four_add_sum_abs {ι : Type*} [Fintype ι]
    {A : ι → Matrix n n 𝕜} (hAh : ∀ j, (A j).IsHermitian) (hA : ∀ j, ‖A j‖ ≤ 1) :
    CFC.abs (∑ j, A j) ≤
      ((Fintype.card ι : ℝ) / 4) • (1 : Matrix n n 𝕜) + ∑ j, CFC.abs (A j) := by
  let S : Matrix n n 𝕜 := ∑ j, A j; let T : Matrix n n 𝕜 := ∑ j, CFC.abs (A j)
  have hS_herm : S.IsHermitian := Finset.sum_induction _ IsHermitian
    (fun _ _ ha hb ↦ ha.add hb) isHermitian_zero fun j _ ↦ hAh j
  have hT_herm : T.IsHermitian := Finset.sum_induction _ IsHermitian
    (fun _ _ ha hb ↦ ha.add hb) isHermitian_zero fun j _ ↦ isHermitian_abs (A j)
  have hle_abs (j : ι) : A j ≤ CFC.abs (A j) := by
    rw [Matrix.le_iff, ← nonneg_iff_posSemidef, CFC.abs_sub_self (A j) (hAh j).isSelfAdjoint]
    exact nsmul_nonneg (CFC.negPart_nonneg (A j)) 2
  have hneg_le_abs (j : ι) : -A j ≤ CFC.abs (A j) := by
    have habs_neg : CFC.abs (-A j) = CFC.abs (A j) := by
      refine (posSemidef_abs (-A j)).sq_inj (posSemidef_abs (A j)) ?_
      rw [abs_mul_self (-A j), abs_mul_self (A j), conjTranspose_neg, neg_mul, mul_neg, neg_neg]
    rw [← habs_neg, Matrix.le_iff, ← nonneg_iff_posSemidef,
      CFC.abs_sub_self (-A j) (hAh j).neg.isSelfAdjoint]
    exact nsmul_nonneg (CFC.negPart_nonneg (-A j)) 2
  have hneg : -S ≤ T := by
    rw [show -S = ∑ j, -A j by simp [S, Finset.sum_neg_distrib]]
    exact Finset.sum_le_sum fun j _ ↦ hneg_le_abs j
  obtain ⟨V, hV, hle⟩ := (IsHermitian.abs_le_add_quarter_isSymmetry hS_herm) hT_herm hneg
    (Finset.sum_le_sum fun j _ ↦ hle_abs j)
  have hT_le_card : T ≤ (Fintype.card ι : ℝ) • (1 : Matrix n n 𝕜) :=
    (Finset.sum_le_sum fun j _ ↦ (posSemidef_abs (A j)).l2_opNorm_le_one_iff.mp
      (by rw [norm_abs]; exact hA j)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ])
  have hVTV_le : V * T * V ≤ (Fintype.card ι : ℝ) • (1 : Matrix n n 𝕜) := by
    rw [Matrix.le_iff] at hT_le_card ⊢
    have hdiff : (Fintype.card ι : ℝ) • (1 : Matrix n n 𝕜) - V * T * V =
        V * ((Fintype.card ι : ℝ) • (1 : Matrix n n 𝕜) - T) * Vᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hV.conjTranspose_eq, hV.mul_self]
    exact hdiff ▸ hT_le_card.mul_mul_conjTranspose_same V
  have hq : (1 / 4 : ℝ) • (V * T * V) ≤ ((Fintype.card ι : ℝ) / 4) • (1 : Matrix n n 𝕜) := by
    have hs := smul_le_smul_of_nonneg_left hVTV_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hmul : (1 / 4 : ℝ) * (Fintype.card ι : ℝ) = (Fintype.card ι : ℝ) / 4 := by ring
    rwa [smul_smul, hmul] at hs
  exact hle.trans (by rw [add_comm _ T]; exact add_le_add_right hq T)

/-- **Corollary `\ref{cortriangle}` (general contractions)**: for any finite family
`A : ι → Matrix n n 𝕜` of contractions (`∀ j, ‖A j‖ ≤ 1`),
`CFC.abs (∑ j, A j) ≤ ((Fintype.card ι : ℝ) / 4) • (1 : Matrix n n 𝕜) + ∑ j, CFC.abs (A j)`. -/
theorem abs_sum_le_card_div_four_add_sum_abs {ι : Type*} [Fintype ι]
    (A : ι → Matrix n n 𝕜) (hA : ∀ j, ‖A j‖ ≤ 1) :
    CFC.abs (∑ j, A j) ≤
      ((Fintype.card ι : ℝ) / 4) • (1 : Matrix n n 𝕜) + ∑ j, CFC.abs (A j) := by
  let B : ι → Matrix (n ⊕ n) (n ⊕ n) 𝕜 := fun j ↦ Matrix.fromBlocks 0 (A j) (A j)ᴴ 0
  have hherm := IsHermitian.abs_sum_le_card_div_four_add_sum_abs
    (fun j ↦ by simp [IsHermitian, fromBlocks_conjTranspose])
    (fun j ↦ l2_opNorm_fromBlocks_zero_offdiag_le_one (hA j))
  have hsumB : ∑ j, B j = Matrix.fromBlocks 0 (∑ j, A j) (∑ j, A j)ᴴ 0 := by
    ext (i | i) (j | j) <;> simp [B, Matrix.sum_apply, conjTranspose_sum]
  have habs_blk : ∀ Z : Matrix n n 𝕜,
      CFC.abs (Matrix.fromBlocks 0 Z Zᴴ 0) = Matrix.fromBlocks (CFC.abs Zᴴ) 0 0 (CFC.abs Z) := by
    intro Z
    have hD_psd := posSemidef_fromBlocks_zero_offdiag (posSemidef_abs Zᴴ) (posSemidef_abs Z)
    have hD_sq :
        Matrix.fromBlocks (CFC.abs Zᴴ) 0 0 (CFC.abs Z) *
            Matrix.fromBlocks (CFC.abs Zᴴ) 0 0 (CFC.abs Z) =
          (Matrix.fromBlocks 0 Z Zᴴ 0)ᴴ * Matrix.fromBlocks 0 Z Zᴴ 0 := by
      have hBh : (Matrix.fromBlocks 0 Z Zᴴ 0 : Matrix (n ⊕ n) (n ⊕ n) 𝕜)ᴴ =
          Matrix.fromBlocks 0 Z Zᴴ 0 := by simp [fromBlocks_conjTranspose]
      rw [hBh, fromBlocks_multiply, fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.abs_mul_self,
        conjTranspose_conjTranspose]
    exact (hD_psd.eq_abs_of_mul_self_eq hD_sq).symm
  have hsum_abs : ∑ j, CFC.abs (B j) =
      Matrix.fromBlocks (∑ j, CFC.abs (A j)ᴴ) 0 0 (∑ j, CFC.abs (A j)) := by
    simp_rw [B, habs_blk]; ext (i | i) (j | j) <;> simp [Matrix.sum_apply]
  rw [hsumB, habs_blk, hsum_abs] at hherm
  rw [Matrix.le_iff] at hherm ⊢
  have heq :
      (((Fintype.card ι : ℝ) / 4) • (1 : Matrix (n ⊕ n) (n ⊕ n) 𝕜) +
          Matrix.fromBlocks (∑ j, CFC.abs (A j)ᴴ) 0 0 (∑ j, CFC.abs (A j)) -
          Matrix.fromBlocks (CFC.abs (∑ j, A j)ᴴ) 0 0 (CFC.abs (∑ j, A j))).submatrix
        Sum.inr Sum.inr =
      ((Fintype.card ι : ℝ) / 4) • (1 : Matrix n n 𝕜) + ∑ j, CFC.abs (A j) -
        CFC.abs (∑ j, A j) := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    ext i j; simp [Matrix.one_apply]
  exact heq ▸ hherm.submatrix (Sum.inr : n → n ⊕ n)

/-- **Corollary `\ref{cortriangle}` (`Fin k` form)**: for `A : Fin k → Matrix n n 𝕜` with
`∀ j, ‖A j‖ ≤ 1`,
`CFC.abs (∑ j, A j) ≤ ((k : ℝ) / 4) • (1 : Matrix n n 𝕜) + ∑ j, CFC.abs (A j)`. -/
theorem abs_sum_fin_le_div_four_add_sum_abs {k : ℕ} (A : Fin k → Matrix n n 𝕜)
    (hA : ∀ j, ‖A j‖ ≤ 1) :
    CFC.abs (∑ j, A j) ≤ ((k : ℝ) / 4) • (1 : Matrix n n 𝕜) + ∑ j, CFC.abs (A j) := by
  simpa only [Fintype.card_fin] using abs_sum_le_card_div_four_add_sum_abs A hA

/-- **Abstract `\eqref{abs2}`**: for three contractions `S, T, R : Matrix n n 𝕜` (`‖S‖ ≤ 1`,
`‖T‖ ≤ 1`, `‖R‖ ≤ 1`),
`CFC.abs (S + T + R) ≤ (3 / 4 : ℝ) • (1 : Matrix n n 𝕜) + (CFC.abs S + CFC.abs T + CFC.abs R)`. -/
theorem abs_add_add_le_three_quarters_add_sum_abs {S T R : Matrix n n 𝕜}
    (hS : ‖S‖ ≤ 1) (hT : ‖T‖ ≤ 1) (hR : ‖R‖ ≤ 1) :
    CFC.abs (S + T + R) ≤
      (3 / 4 : ℝ) • (1 : Matrix n n 𝕜) + (CFC.abs S + CFC.abs T + CFC.abs R) := by
  let A : Fin 3 → Matrix n n 𝕜 := ![S, T, R]
  have hA : ∀ j : Fin 3, ‖A j‖ ≤ 1 := fun j ↦ by fin_cases j <;> assumption
  simpa [A, Fin.sum_univ_three, add_assoc] using abs_sum_fin_le_div_four_add_sum_abs A hA

/-- **Two-contraction triangle inequality (`\eqref{twocont}`)**: for contractions
`C₁, C₂ : Matrix n n 𝕜` (`‖C₁‖ ≤ 1`, `‖C₂‖ ≤ 1`),
`CFC.abs (C₁ + C₂) ≤ (1 / 2 : ℝ) • (1 : Matrix n n 𝕜) + (CFC.abs C₁ + CFC.abs C₂)`. -/
theorem abs_add_le_half_add_sum_abs {C₁ C₂ : Matrix n n 𝕜}
    (hC₁ : ‖C₁‖ ≤ 1) (hC₂ : ‖C₂‖ ≤ 1) :
    CFC.abs (C₁ + C₂) ≤ (1 / 2 : ℝ) • (1 : Matrix n n 𝕜) + (CFC.abs C₁ + CFC.abs C₂) := by
  let A : Fin 2 → Matrix n n 𝕜 := ![C₁, C₂]
  have hA : ∀ j : Fin 2, ‖A j‖ ≤ 1 := fun j ↦ by fin_cases j <;> assumption
  have h := abs_sum_fin_le_div_four_add_sum_abs A hA
  norm_num [A, Fin.sum_univ_two] at h ⊢; exact h

private def refereeVec (s : ℝ) : Fin 3 → ℝ := ![1, s * (1 / 2), s * (Real.sqrt 3 / 2)]
private def refereeProj (s : ℝ) : Matrix (Fin 3) (Fin 3) 𝕜 :=
  Matrix.of fun i j ↦ (((1 / 2 : ℝ) * refereeVec s i * refereeVec s j : ℝ) : 𝕜)
private def refereeSymm : Matrix (Fin 3) (Fin 3) 𝕜 := Matrix.diagonal ![1, 1, -1]
private lemma referee_col_mul (a b : Fin 3 → ℝ) :
    (Matrix.of fun i (_ : Unit) ↦ (((Real.sqrt 2 : ℝ)⁻¹ * a i : ℝ) : 𝕜))ᴴ *
        (Matrix.of fun i (_ : Unit) ↦ (((Real.sqrt 2 : ℝ)⁻¹ * b i : ℝ) : 𝕜)) =
      (((1 / 2 : ℝ) * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) : ℝ) : 𝕜) • 1 := by
  have hinv2 : ((Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ : ℝ) = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three, Matrix.of_apply,
    RCLike.star_def, RCLike.conj_ofReal, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, ← RCLike.ofReal_mul, ← RCLike.ofReal_add]
  congr 1
  calc (Real.sqrt 2)⁻¹ * a 0 * ((Real.sqrt 2)⁻¹ * b 0) +
          (Real.sqrt 2)⁻¹ * a 1 * ((Real.sqrt 2)⁻¹ * b 1) +
          (Real.sqrt 2)⁻¹ * a 2 * ((Real.sqrt 2)⁻¹ * b 2)
      = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) := by ring
    _ = _ := by rw [hinv2]

private lemma referee_projections_data :
    let P : Matrix (Fin 3) (Fin 3) 𝕜 := refereeProj 1
    let Q : Matrix (Fin 3) (Fin 3) 𝕜 := refereeProj (-1)
    let V : Matrix (Fin 3) (Fin 3) 𝕜 := refereeSymm
    let C₁ := P - Q
    let C₂ := V * (P - Q) * Vᴴ
    P.PosSemidef ∧ Q.PosSemidef ∧ P * P = P ∧ Q * Q = Q ∧ P * Q = 0 ∧ Q * P = 0 ∧
      P.rank = 1 ∧ Q.rank = 1 ∧ ‖C₁‖ ≤ 1 ∧ ‖C₂‖ ≤ 1 ∧
      CFC.abs (C₁ + C₂) = Matrix.diagonal ![1, 1, (0 : 𝕜)] ∧
      CFC.abs C₁ + CFC.abs C₂ = Matrix.diagonal ![(2 : 𝕜), (1 / 2 : 𝕜), (3 / 2 : 𝕜)] := by
  intro P Q V C₁ C₂
  let col (s : ℝ) : Matrix (Fin 3) Unit 𝕜 :=
    Matrix.of fun i _ ↦ (((Real.sqrt 2 : ℝ)⁻¹ * refereeVec s i : ℝ) : 𝕜)
  have hinv2 : ((Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ : ℝ) = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have hfac (s : ℝ) : (refereeProj s : Matrix (Fin 3) (Fin 3) 𝕜) = col s * (col s)ᴴ := by
    ext i j
    simp only [refereeProj, col, Matrix.mul_apply, conjTranspose_apply, Fintype.univ_punit,
      Finset.sum_singleton, Matrix.of_apply, RCLike.star_def, RCLike.conj_ofReal,
      ← RCLike.ofReal_mul]
    congr 1; rw [← hinv2]; ring
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hcol_dot (s t : ℝ) :
      (col s)ᴴ * col t = (((1 / 2 : ℝ) * (1 + s * t) : ℝ) : 𝕜) • 1 := by
    have hdot : 1 / 2 * (refereeVec s 0 * refereeVec t 0 + refereeVec s 1 * refereeVec t 1 +
        refereeVec s 2 * refereeVec t 2) = 1 / 2 * (1 + s * t) := by
      simp only [refereeVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      calc 1 / 2 * (1 * 1 + s * (1 / 2) * (t * (1 / 2)) +
              s * (Real.sqrt 3 / 2) * (t * (Real.sqrt 3 / 2)))
          = 1 / 2 * (1 + s * t * (1 / 4 + (Real.sqrt 3 * Real.sqrt 3) / 4)) := by ring
        _ = 1 / 2 * (1 + s * t) := by rw [hsq3]; ring
    rw [referee_col_mul, hdot]
  have hproj_mul (s t : ℝ) : refereeProj (𝕜 := 𝕜) s * refereeProj t =
      (((1 / 2 : ℝ) * (1 + s * t) : ℝ) : 𝕜) • (col s * (col t)ᴴ) := by
    rw [hfac s, hfac t, show col s * (col s)ᴴ * (col t * (col t)ᴴ) =
      col s * ((col s)ᴴ * col t) * (col t)ᴴ by simp only [Matrix.mul_assoc],
      hcol_dot, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hP_psd : P.PosSemidef := by
    change (refereeProj 1 : Matrix (Fin 3) (Fin 3) 𝕜).PosSemidef
    rw [hfac 1]; exact posSemidef_self_mul_conjTranspose (col 1)
  have hQ_psd : Q.PosSemidef := by
    change (refereeProj (-1) : Matrix (Fin 3) (Fin 3) 𝕜).PosSemidef
    rw [hfac (-1)]; exact posSemidef_self_mul_conjTranspose (col (-1))
  have hPP : P * P = P := by
    change refereeProj (𝕜 := 𝕜) 1 * refereeProj 1 = refereeProj 1; rw [hproj_mul, hfac 1]; norm_num
  have hQQ : Q * Q = Q := by
    change refereeProj (𝕜 := 𝕜) (-1) * refereeProj (-1) = refereeProj (-1)
    rw [hproj_mul, hfac (-1)]; norm_num
  have hPQ : P * Q = 0 := by
    change refereeProj (𝕜 := 𝕜) 1 * refereeProj (-1) = 0; rw [hproj_mul]; norm_num
  have hQP : Q * P = 0 := by
    change refereeProj (𝕜 := 𝕜) (-1) * refereeProj 1 = 0; rw [hproj_mul]; norm_num
  have hrank (s : ℝ) : (refereeProj (𝕜 := 𝕜) s).rank = 1 :=
    (hfac s).symm ▸ rank_outer_unit_eq_one (col s) (i := 0)
      (by rw [← hfac s]; simp [refereeProj, refereeVec])
  have habs_C₁ : CFC.abs C₁ = P + Q := by
    refine ((hP_psd.add hQ_psd).eq_abs_of_mul_self_eq ?_).symm
    have hC₁h : C₁ᴴ = C₁ := (hP_psd.isHermitian.sub hQ_psd.isHermitian).eq
    calc (P + Q) * (P + Q) = P * P + P * Q + Q * P + Q * Q := by noncomm_ring
      _ = P * P - P * Q - Q * P + Q * Q := by rw [hPQ, hQP]; abel
      _ = C₁ᴴ * C₁ := by rw [hC₁h]; dsimp [C₁]; noncomm_ring
  have hV_symm : V.IsSymmetry := by
    rw [isSymmetry_iff_isHermitian_mul_self]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [V, refereeSymm], ?_⟩
    rw [show V = Matrix.diagonal ![1, 1, -1] from rfl, diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have habs_C₂ : CFC.abs C₂ = V * (P + Q) * V := by
    refine ((hV_symm.conj_posSemidef (hP_psd.add hQ_psd)).eq_abs_of_mul_self_eq ?_).symm
    have hVV : V * V = 1 := hV_symm.mul_self; have hVh : Vᴴ = V := hV_symm.conjTranspose_eq
    have hC₁h : C₁ᴴ = C₁ := (hP_psd.isHermitian.sub hQ_psd.isHermitian).eq
    calc (V * (P + Q) * V) * (V * (P + Q) * V)
        = V * ((P + Q) * (V * V) * (P + Q)) * V := by simp only [Matrix.mul_assoc]
      _ = V * (C₁ᴴ * C₁) * V := by rw [hVV, Matrix.mul_one, ← habs_C₁, Matrix.abs_mul_self]
      _ = V * (C₁ᴴ * (V * V) * C₁) * V := by rw [hVV, Matrix.mul_one]
      _ = C₂ᴴ * C₂ := by
          rw [show C₂ = V * C₁ * V by dsimp [C₂]; rw [hVh], conjTranspose_mul, conjTranspose_mul,
            hVh, hC₁h]; simp only [Matrix.mul_assoc]
  have hs3 : (algebraMap ℝ 𝕜 (Real.sqrt 3)) ^ 2 = 3 := by
    change ((Real.sqrt 3 : ℝ) : 𝕜) ^ 2 = 3
    rw [sq, ← RCLike.ofReal_mul, hsq3, RCLike.ofReal_ofNat]
  have hPQ_le_one : P + Q ≤ 1 := by
    let z : Matrix (Fin 3) Unit 𝕜 := Matrix.of fun i _ ↦ match i with
      | 0 => 0 | 1 => -(((Real.sqrt 3 / 2 : ℝ) : 𝕜)) | 2 => ((1 / 2 : ℝ) : 𝕜)
    let zR : Matrix (Fin 3) Unit ℝ := Matrix.of fun i _ ↦ match i with
      | 0 => 0 | 1 => -(Real.sqrt 3 / 2) | 2 => 1 / 2
    have hdiffR : (1 : Matrix (Fin 3) (Fin 3) ℝ) -
        (refereeProj (𝕜 := ℝ) 1 + refereeProj (-1)) = zR * zRᴴ := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
        conjTranspose_apply, Fintype.univ_punit, Finset.sum_singleton, refereeProj, refereeVec,
        zR, Matrix.of_apply, star_trivial]
      fin_cases i <;> fin_cases j <;>
        (dsimp; ring_nf) <;> rw [sq, hsq3] <;> norm_num
    have hdiff : (1 : Matrix (Fin 3) (Fin 3) 𝕜) - (P + Q) = z * zᴴ := by
      ext i j
      have hij := congrFun (congrFun hdiffR i) j
      have hm := congrArg (algebraMap ℝ 𝕜) hij
      fin_cases i <;> fin_cases j <;>
        simpa [P, Q, z, zR, refereeProj, Matrix.one_apply, Matrix.mul_apply,
          RCLike.conj_ofReal] using hm
    exact Matrix.le_iff.mpr (hdiff ▸ posSemidef_self_mul_conjTranspose z)
  have hC₁_norm : ‖C₁‖ ≤ 1 := by
    rw [← norm_abs, habs_C₁]; exact (hP_psd.add hQ_psd).l2_opNorm_le_one_iff.mpr hPQ_le_one
  have hC₂_norm : ‖C₂‖ ≤ 1 := by
    rw [← norm_abs, habs_C₂]
    refine (hV_symm.conj_posSemidef (hP_psd.add hQ_psd)).l2_opNorm_le_one_iff.mpr ?_
    rw [Matrix.le_iff]
    have hdiff :
        (1 : Matrix (Fin 3) (Fin 3) 𝕜) - V * (P + Q) * V = V * (1 - (P + Q)) * Vᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV_symm.conjTranspose_eq,
        hV_symm.mul_self]
    exact hdiff ▸ (Matrix.le_iff.mp hPQ_le_one).mul_mul_conjTranspose_same V
  have hsum_val : C₁ + C₂ = Matrix.of fun i j : Fin 3 ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C₁, C₂, P, Q, V, refereeProj, refereeSymm, refereeVec, map_ofNat] <;>
      norm_num
  have habs_sum : CFC.abs (C₁ + C₂) = Matrix.diagonal ![1, 1, (0 : 𝕜)] := by
    refine ((PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp).eq_abs_of_mul_self_eq ?_).symm
    have hsq1 : Matrix.diagonal ![1, 1, (0 : 𝕜)] * Matrix.diagonal ![1, 1, (0 : 𝕜)] =
        Matrix.diagonal ![1, 1, (0 : 𝕜)] := by
      rw [diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> simp
    rw [hsq1, hsum_val]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have habs_sum_diag :
      CFC.abs C₁ + CFC.abs C₂ = Matrix.diagonal ![(2 : 𝕜), (1 / 2 : 𝕜), (3 / 2 : 𝕜)] := by
    rw [habs_C₁, habs_C₂]; ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three, P, Q, V,
      refereeProj, refereeSymm, refereeVec, Matrix.of_apply, Matrix.diagonal_apply]
    (fin_cases i <;> fin_cases j <;>
      (dsimp; push_cast; ring_nf));
    rw [hs3]; norm_num
  exact ⟨hP_psd, hQ_psd, hPP, hQQ, hPQ, hQP, hrank 1, hrank (-1),
    hC₁_norm, hC₂_norm, habs_sum, habs_sum_diag⟩
/-- **Referee's explicit `Fin 3` sharpness example `\eqref{exref}`**: orthogonal rank-one
projections `P, Q : Matrix (Fin 3) (Fin 3) 𝕜` give contractions `C₁ = P - Q` and
`C₂ = V * (P - Q) * Vᴴ` (`V = diag(1, 1, -1)`) satisfying `|C₁ + C₂| = diag(1, 1, 0)` and
`|C₁| + |C₂| = diag(2, 1 / 2, 3 / 2)`, so `¬ (|C₁ + C₂| ≤ c • 1 + |C₁| + |C₂|)` for every
`c < 1 / 2`. -/
theorem fin_three_referee_example :
    let p : Fin 3 → ℝ := ![1, 1 / 2, Real.sqrt 3 / 2]
    let q : Fin 3 → ℝ := ![1, -(1 / 2), -(Real.sqrt 3 / 2)]
    let P : Matrix (Fin 3) (Fin 3) 𝕜 := Matrix.of fun i j ↦ (((1 / 2 : ℝ) * p i * p j : ℝ) : 𝕜)
    let Q : Matrix (Fin 3) (Fin 3) 𝕜 := Matrix.of fun i j ↦ (((1 / 2 : ℝ) * q i * q j : ℝ) : 𝕜)
    let V : Matrix (Fin 3) (Fin 3) 𝕜 := Matrix.diagonal ![1, 1, -1]
    let C₁ : Matrix (Fin 3) (Fin 3) 𝕜 := P - Q
    let C₂ : Matrix (Fin 3) (Fin 3) 𝕜 := V * (P - Q) * Vᴴ
    P.PosSemidef ∧ Q.PosSemidef ∧ P * P = P ∧ Q * Q = Q ∧ P * Q = 0 ∧ Q * P = 0 ∧
      P.rank = 1 ∧ Q.rank = 1 ∧ ‖C₁‖ ≤ 1 ∧ ‖C₂‖ ≤ 1 ∧
      CFC.abs (C₁ + C₂) = Matrix.diagonal ![1, 1, (0 : 𝕜)] ∧
      CFC.abs C₁ + CFC.abs C₂ = Matrix.diagonal ![(2 : 𝕜), (1 / 2 : 𝕜), (3 / 2 : 𝕜)] ∧
      ∀ {c : ℝ}, c < 1 / 2 →
        ¬ (CFC.abs (C₁ + C₂) ≤ c • (1 : Matrix (Fin 3) (Fin 3) 𝕜) + (CFC.abs C₁ + CFC.abs C₂)) := by
  intro p q P Q V C₁ C₂
  have hP_eq : P = refereeProj 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, p, refereeProj, refereeVec]
  have hQ_eq : Q = refereeProj (-1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, q, refereeProj, refereeVec]
  have hV_eq : V = refereeSymm := rfl
  obtain ⟨hP_psd, hQ_psd, hPP, hQQ, hPQ, hQP, hPr, hQr, hC₁, hC₂, habs_sum, habs_diag⟩ :=
    referee_projections_data (𝕜 := 𝕜)
  rw [← hP_eq] at hP_psd hPP hPQ hQP hPr hC₁ hC₂ habs_sum habs_diag
  rw [← hQ_eq] at hQ_psd hQQ hPQ hQP hQr hC₁ hC₂ habs_sum habs_diag
  rw [← hV_eq] at hC₂ habs_sum habs_diag
  refine ⟨hP_psd, hQ_psd, hPP, hQQ, hPQ, hQP, hPr, hQr, hC₁, hC₂, habs_sum, habs_diag, ?_⟩
  intro c hc hle
  rw [habs_sum, habs_diag, Matrix.le_iff] at hle
  have hdiag := hle.diag_nonneg (i := (1 : Fin 3))
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, Matrix.one_apply_eq, mul_one,
    diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero] at hdiag
  have hval : (c : 𝕜) + (1 / 2 : 𝕜) - 1 = ((c - 1 / 2 : ℝ) : 𝕜) := by push_cast; ring
  rw [hval, RCLike.nonneg_iff] at hdiag
  linarith [show 0 ≤ c - 1 / 2 by simpa only [RCLike.ofReal_re] using hdiag.1]
/-- **Even-`k` sharpness for Corollary `\ref{cortriangle}`**: whenever `3 ≤ Fintype.card n`,
`1 < k`, `Even k`, and `c < (k : ℝ) / 4`, there exists a family `A : Fin k → Matrix n n 𝕜` of
contractions (`∀ j, ‖A j‖ ≤ 1`) violating
`CFC.abs (∑ j, A j) ≤ c • (1 : Matrix n n 𝕜) + ∑ j, CFC.abs (A j)`. -/
theorem not_abs_sum_fin_le_of_even_lt_div_four (hn : 3 ≤ Fintype.card n) {k : ℕ}
    (hk : 1 < k) (heven : Even k) {c : ℝ} (hc : c < (k : ℝ) / 4) :
    ∃ A : Fin k → Matrix n n 𝕜,
      (∀ j, ‖A j‖ ≤ 1) ∧
        ¬ (CFC.abs (∑ j, A j) ≤ c • (1 : Matrix n n 𝕜) + ∑ j, CFC.abs (A j)) := by
  obtain ⟨l, hkl⟩ := heven
  have hl_pos : 0 < l := Nat.pos_of_ne_zero fun hl0 ↦ by rw [hl0, add_zero] at hkl; omega
  have hl_real : (0 : ℝ) < l := Nat.cast_pos.mpr hl_pos
  subst hkl
  have hc' : c < ((l : ℝ) + l) / 4 := by simpa [Nat.cast_add] using hc
  obtain ⟨-, -, -, -, -, -, -, -, hC₁_norm, hC₂_norm, habs_sum, habs_diag⟩ :=
    referee_projections_data (𝕜 := 𝕜)
  let C₁ : Matrix (Fin 3) (Fin 3) 𝕜 := refereeProj 1 - refereeProj (-1)
  let C₂ : Matrix (Fin 3) (Fin 3) 𝕜 :=
    refereeSymm * (refereeProj 1 - refereeProj (-1)) * refereeSymmᴴ
  have hcard : Fintype.card n = Fintype.card (Fin 3 ⊕ Fin (Fintype.card n - 3)) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  let e : n ≃ Fin 3 ⊕ Fin (Fintype.card n - 3) := Fintype.equivOfCardEq hcard
  let emb : Matrix (Fin 3) (Fin 3) 𝕜 → Matrix n n 𝕜 :=
    fun M ↦ (Matrix.fromBlocks M 0 0 (0 : Matrix (Fin (Fintype.card n - 3))
      (Fin (Fintype.card n - 3)) 𝕜)).submatrix e e
  let A : Fin (l + l) → Matrix n n 𝕜 := fun j ↦ if j.val < l then emb C₁ else emb C₂
  refine ⟨A, fun j ↦ ?_, fun hle ↦ ?_⟩
  · dsimp only [A]; split_ifs
    · exact l2_opNorm_submatrix_fromBlocks_zero_le_one e hC₁_norm
    · exact l2_opNorm_submatrix_fromBlocks_zero_le_one e hC₂_norm
  · have hsplit : ∀ f : Fin (l + l) → Matrix n n 𝕜, ∀ X Y : Matrix n n 𝕜,
        (∀ j, f j = if j.val < l then X else Y) → ∑ j : Fin (l + l), f j = (l : ℝ) • (X + Y) :=
      fun f X Y hf ↦ by
        rw [Fin.sum_univ_add]; simp [hf, Fin.is_lt, Nat.cast_smul_eq_nsmul, smul_add]
    have hsmul_emb (M : Matrix (Fin 3) (Fin 3) 𝕜) : (l : ℝ) • emb M = emb ((l : ℝ) • M) := by
      ext i j; dsimp [emb]; rcases e i with a | a <;> rcases e j with b | b <;> simp
    have hsum_A : ∑ j, A j = emb ((l : ℝ) • (C₁ + C₂)) := by
      rw [hsplit A (emb C₁) (emb C₂) (fun _ ↦ rfl), ← hsmul_emb]
      congr 1; ext i j; dsimp [emb]; rcases e i with a | a <;> rcases e j with b | b <;> simp
    have habs_sub : ∀ M : Matrix (Fin 3) (Fin 3) 𝕜, CFC.abs (emb M) = emb (CFC.abs M) := by
      intro M
      have hsub_psd :=
        (posSemidef_fromBlocks_zero_offdiag (posSemidef_abs M)
          (PosSemidef.zero (n := Fin (Fintype.card n - 3)))).submatrix e
      have hsq : emb (CFC.abs M) * emb (CFC.abs M) = (emb M)ᴴ * emb M := by
        dsimp [emb]
        rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
        congr 1; simp [fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.abs_mul_self]
      exact (hsub_psd.eq_abs_of_mul_self_eq hsq).symm
    have hsum_abs : ∑ j, CFC.abs (A j) = emb ((l : ℝ) • (CFC.abs C₁ + CFC.abs C₂)) := by
      rw [hsplit (fun j ↦ CFC.abs (A j)) (emb (CFC.abs C₁)) (emb (CFC.abs C₂)) fun j ↦ ?_,
        ← hsmul_emb]
      · congr 1; ext i j; dsimp [emb]; rcases e i with a | a <;> rcases e j with b | b <;> simp
      · dsimp only [A]; split_ifs <;> exact habs_sub _
    rw [hsum_A, hsum_abs] at hle
    have habs_smul : CFC.abs ((l : ℝ) • (C₁ + C₂)) = (l : ℝ) • CFC.abs (C₁ + C₂) := by
      have hpsd : ((l : ℝ) • CFC.abs (C₁ + C₂)).PosSemidef := by
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
        exact (posSemidef_abs (C₁ + C₂)).smul (RCLike.nonneg_iff.mpr ⟨by simp, by simp⟩)
      have hsq : ((l : ℝ) • CFC.abs (C₁ + C₂)) * ((l : ℝ) • CFC.abs (C₁ + C₂)) =
          ((l : ℝ) • (C₁ + C₂))ᴴ * ((l : ℝ) • (C₁ + C₂)) := by
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) (l : ℝ) (C₁ + C₂),
          RCLike.real_smul_eq_coe_smul (K := 𝕜) (l : ℝ) (CFC.abs (C₁ + C₂)),
          conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
          Matrix.abs_mul_self]
      exact (hpsd.eq_abs_of_mul_self_eq hsq).symm
    rw [habs_sub, habs_smul] at hle
    have hsub := submatrix_fromBlocks_inl_le e hle rfl
    rw [habs_sum, habs_diag, Matrix.le_iff] at hsub
    have hdiag := hsub.diag_nonneg (i := (1 : Fin 3))
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero] at hdiag
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
      RCLike.real_smul_eq_coe_smul (K := 𝕜),
      show (1 / 2 : 𝕜) = ((1 / 2 : ℝ) : 𝕜) by push_cast; rfl,
      show (1 : 𝕜) = ((1 : ℝ) : 𝕜) by simp] at hdiag
    simp only [smul_eq_mul, ← RCLike.ofReal_mul, ← RCLike.ofReal_add, ← RCLike.ofReal_sub] at hdiag
    rw [RCLike.nonneg_iff, RCLike.ofReal_re] at hdiag
    linarith [hdiag.1]
end ContractionTriangle
/-! ### Section 4 (Part 5): The Odd-`k` Optimality Conjecture -/
section OddContractionConjecture
/-- **Optimal constant `k / 4` predicate** for the contraction triangle inequality over `𝕜`. -/
@[expose] def IsOptimalContractionTriangleConst (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) : Prop :=
  ∀ c : ℝ, c < (k : ℝ) / 4 → ∃ (m : ℕ) (A : Fin k → Matrix (Fin m) (Fin m) 𝕜),
    (∀ j, ‖A j‖ ≤ 1) ∧
      ¬ (CFC.abs (∑ j, A j) ≤ c • (1 : Matrix (Fin m) (Fin m) 𝕜) + ∑ j, CFC.abs (A j))
/-- Definitional expansion of `Matrix.IsOptimalContractionTriangleConst`. -/
theorem isOptimalContractionTriangleConst_def (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) :
    IsOptimalContractionTriangleConst 𝕜 k ↔
      ∀ c : ℝ, c < (k : ℝ) / 4 → ∃ (m : ℕ) (A : Fin k → Matrix (Fin m) (Fin m) 𝕜),
        (∀ j, ‖A j‖ ≤ 1) ∧
          ¬ (CFC.abs (∑ j, A j) ≤ c • (1 : Matrix (Fin m) (Fin m) 𝕜) + ∑ j, CFC.abs (A j)) :=
  Iff.rfl
/-- **Bourin–Lee Odd-`k` Contraction Triangle Conjecture** (line 663). -/
@[expose] def OddContractionTriangleConjecture (𝕜 : Type*) [RCLike 𝕜] : Prop :=
  ∀ k : ℕ, 1 < k → Odd k → IsOptimalContractionTriangleConst 𝕜 k
/-- Definitional expansion of `Matrix.OddContractionTriangleConjecture`. -/
theorem oddContractionTriangleConjecture_def (𝕜 : Type*) [RCLike 𝕜] :
    OddContractionTriangleConjecture 𝕜 ↔
      ∀ k : ℕ, 1 < k → Odd k → IsOptimalContractionTriangleConst 𝕜 k := Iff.rfl
/-- **Bourin–Lee Three-Contractions Optimal Constant Conjecture** (`\eqref{abs2}`, line 72). -/
@[expose] def ThreeContractionsOptimalConjecture (𝕜 : Type*) [RCLike 𝕜] : Prop :=
  IsOptimalContractionTriangleConst 𝕜 3
/-- Definitional expansion of `Matrix.ThreeContractionsOptimalConjecture`. -/
theorem threeContractionsOptimalConjecture_def (𝕜 : Type*) [RCLike 𝕜] :
    ThreeContractionsOptimalConjecture 𝕜 ↔ IsOptimalContractionTriangleConst 𝕜 3 := Iff.rfl
/-- Equivalence via zero-padding: `IsOptimalContractionTriangleConst 𝕜 k` holds iff
for every `c < k / 4`, counterexamples exist in all sufficiently large dimensions `m`. -/
theorem isOptimalContractionTriangleConst_iff_eventually (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) :
    IsOptimalContractionTriangleConst 𝕜 k ↔
      ∀ c : ℝ, c < (k : ℝ) / 4 →
        ∀ᶠ m : ℕ in Filter.atTop, ∃ A : Fin k → Matrix (Fin m) (Fin m) 𝕜,
          (∀ j, ‖A j‖ ≤ 1) ∧
            ¬ (CFC.abs (∑ j, A j) ≤ c • (1 : Matrix (Fin m) (Fin m) 𝕜) + ∑ j, CFC.abs (A j)) := by
  rw [isOptimalContractionTriangleConst_def]; constructor
  · intro h c hc; obtain ⟨M, A, hA, hnot⟩ := h c hc; rw [Filter.eventually_atTop]
    refine ⟨M, fun m hm ↦ ?_⟩
    have hcard : Fintype.card (Fin m) = Fintype.card (Fin M ⊕ Fin (m - M)) := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    let e : Fin m ≃ Fin M ⊕ Fin (m - M) := Fintype.equivOfCardEq hcard
    let pad : Matrix (Fin M) (Fin M) 𝕜 → Matrix (Fin m) (Fin m) 𝕜 :=
      fun X ↦ (Matrix.fromBlocks X 0 0 (0 : Matrix (Fin (m - M)) (Fin (m - M)) 𝕜)).submatrix e e
    refine ⟨fun j ↦ pad (A j), fun j ↦ l2_opNorm_submatrix_fromBlocks_zero_le_one e (hA j), ?_⟩
    intro hle; apply hnot
    have habs_pad : ∀ X : Matrix (Fin M) (Fin M) 𝕜, CFC.abs (pad X) = pad (CFC.abs X) := by
      intro X
      have hsub_psd :=
        (posSemidef_fromBlocks_zero_offdiag (posSemidef_abs X)
          (PosSemidef.zero (n := Fin (m - M)))).submatrix e
      have hsq : pad (CFC.abs X) * pad (CFC.abs X) = (pad X)ᴴ * pad X := by
        dsimp [pad]
        rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
        congr 1; simp [fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.abs_mul_self]
      exact (hsub_psd.eq_abs_of_mul_self_eq hsq).symm
    have hsum_pad : ∑ j, pad (A j) = pad (∑ j, A j) := sum_submatrix_fromBlocks_zero e A
    have hsum_abs_pad : ∑ j, CFC.abs (pad (A j)) = pad (∑ j, CFC.abs (A j)) := by
      simp_rw [habs_pad]
      exact sum_submatrix_fromBlocks_zero e (fun j ↦ CFC.abs (A j))
    rw [hsum_pad, habs_pad, hsum_abs_pad] at hle
    exact submatrix_fromBlocks_inl_le e hle rfl
  · intro h c hc; obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (h c hc); exact ⟨M, hM M le_rfl⟩
/-- Under standard Lean axioms reformulation of `ThreeContractionsOptimalConjecture` in terms of
  triples. -/
theorem threeContractionsOptimalConjecture_iff_triple (𝕜 : Type*) [RCLike 𝕜] :
    ThreeContractionsOptimalConjecture 𝕜 ↔
      ∀ c : ℝ, c < 3 / 4 →
        ∃ (m : ℕ) (S T R : Matrix (Fin m) (Fin m) 𝕜),
          ‖S‖ ≤ 1 ∧ ‖T‖ ≤ 1 ∧ ‖R‖ ≤ 1 ∧
            ¬ (CFC.abs (S + T + R) ≤
              c • (1 : Matrix (Fin m) (Fin m) 𝕜) + (CFC.abs S + CFC.abs T + CFC.abs R)) := by
  rw [threeContractionsOptimalConjecture_def, isOptimalContractionTriangleConst_def]; constructor
  · intro h c hc; obtain ⟨m, A, hA, hnot⟩ := h c (by norm_num at hc ⊢; exact hc)
    exact ⟨m, A 0, A 1, A 2, hA 0, hA 1, hA 2, by simpa [Fin.sum_univ_three, add_assoc] using hnot⟩
  · intro h c hc; obtain ⟨m, S, T, R, hS, hT, hR, hnot⟩ := h c (by norm_num at hc ⊢; exact hc)
    let A : Fin 3 → Matrix (Fin m) (Fin m) 𝕜 := ![S, T, R]
    exact ⟨m, A, fun j ↦ by fin_cases j <;> assumption,
      by simpa [A, Fin.sum_univ_three, add_assoc] using hnot⟩
/-- The odd-`k` conjecture implies the three-contractions conjecture (`k = 3`). -/
theorem oddContractionTriangleConjecture_implies_three (𝕜 : Type*) [RCLike 𝕜]
    (h : OddContractionTriangleConjecture 𝕜) : ThreeContractionsOptimalConjecture 𝕜 :=
  h 3 (by norm_num) ⟨1, rfl⟩
/-- Unconditional verification of `IsOptimalContractionTriangleConst` for even `k > 1`. -/
theorem isOptimalContractionTriangleConst_of_even (𝕜 : Type*) [RCLike 𝕜] {k : ℕ}
    (hk : 1 < k) (heven : Even k) : IsOptimalContractionTriangleConst 𝕜 k := by
  intro c hc; obtain ⟨A, hA, hnot⟩ :=
    not_abs_sum_fin_le_of_even_lt_div_four (𝕜 := 𝕜) (n := Fin 3) (by simp) hk heven hc
  exact ⟨3, A, hA, hnot⟩
/-- Sharpness of `1 < k`: for `k = 1`, `IsOptimalContractionTriangleConst 𝕜 1` is false because
constant `c = 0 < 1 / 4` always suffices (`|A₀| ≤ 0 • 1 + |A₀|`). -/
theorem not_isOptimalContractionTriangleConst_one (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsOptimalContractionTriangleConst 𝕜 1 := by
  intro h; obtain ⟨m, A, -, hnot⟩ := h 0 (by norm_num); apply hnot; simp
/-- Unconditional `1 / 2` lower bound for `k = 3`: for every `c < 1 / 2`, there exist three
contractions `S, T, R : Matrix (Fin 3) (Fin 3) 𝕜` violating
`CFC.abs (S + T + R) ≤ c • 1 + (CFC.abs S + CFC.abs T + CFC.abs R)`. -/
theorem exists_three_contractions_lt_half_counterexample {𝕜 : Type*} [RCLike 𝕜]
    {c : ℝ} (hc : c < 1 / 2) :
    ∃ S T R : Matrix (Fin 3) (Fin 3) 𝕜,
      ‖S‖ ≤ 1 ∧ ‖T‖ ≤ 1 ∧ ‖R‖ ≤ 1 ∧
        ¬ (CFC.abs (S + T + R) ≤
          c • (1 : Matrix (Fin 3) (Fin 3) 𝕜) + (CFC.abs S + CFC.abs T + CFC.abs R)) := by
  obtain ⟨-, -, -, -, -, -, -, -, hC₁, hC₂, _, _, hfail⟩ := fin_three_referee_example (𝕜 := 𝕜)
  refine ⟨_, _, 0, hC₁, hC₂, by simp, ?_⟩
  have habs0 : CFC.abs (0 : Matrix (Fin 3) (Fin 3) 𝕜) = 0 := abs_of_posSemidef PosSemidef.zero
  simpa only [add_zero, habs0] using hfail hc
end OddContractionConjecture

/-! ### Joint Intended-Domain Non-Vacuity Witness -/
section JointWitness

/-- **Joint intended-domain non-vacuity witness**: explicit non-diagonal, pairwise non-commuting
`Fin 3` matrices `A, B, C, S, T` (with `B` non-Hermitian normal and `S` indefinite Hermitian)
jointly satisfying all hypotheses and conclusions of `\ref{corschurnormal}`,
`\ref{corschurnormal2}`, `\eqref{int}`, `\ref{cortriangle}`, and `\eqref{abs2}`. -/
theorem exists_nondiagonal_noncommuting_section4_witness_fin_three {𝕜 : Type*} [RCLike 𝕜] :
    let A : Matrix (Fin 3) (Fin 3) 𝕜 :=
      (1 / 2 : 𝕜) • (Matrix.single 0 0 1 + Matrix.single 0 1 1 +
        Matrix.single 1 0 1 + Matrix.single 1 1 1)
    let B : Matrix (Fin 3) (Fin 3) 𝕜 := Matrix.of fun i j : Fin 3 ↦ if j = i + 1 then 1 else 0
    let C : Matrix (Fin 3) (Fin 3) 𝕜 :=
      (1 / 2 : 𝕜) • (Matrix.single 1 1 1 + Matrix.single 1 2 1 +
        Matrix.single 2 1 1 + Matrix.single 2 2 1)
    let S : Matrix (Fin 3) (Fin 3) 𝕜 := A - C
    let T : Matrix (Fin 3) (Fin 3) 𝕜 := A + C
    IsStarNormal A ∧ IsStarNormal B ∧ IsStarNormal C ∧ B ≠ Bᴴ ∧
      A 0 1 ≠ 0 ∧ B 0 1 ≠ 0 ∧ C 1 2 ≠ 0 ∧
      A * B ≠ B * A ∧ A * C ≠ C * A ∧ B * C ≠ C * B ∧ S * T ≠ T * S ∧
      S.IsHermitian ∧ T.IsHermitian ∧ -S ≤ T ∧ S ≤ T ∧
      ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧ ‖C‖ ≤ 1 ∧
      (∃ V ∈ unitaryGroup (Fin 3) 𝕜,
        CFC.abs (A ⊙ B) ≤
          (CFC.abs A ⊙ CFC.abs B) + (1 / 4 : ℝ) • (V * (CFC.abs A ⊙ CFC.abs B) * Vᴴ)) ∧
      (∃ V : Matrix (Fin 3) (Fin 3) 𝕜, V.IsSymmetry ∧
        (1 / 2 : ℝ) • CFC.abs (A ⊙ B + Aᴴ ⊙ Bᴴ) ≤
          (CFC.abs A ⊙ CFC.abs B) + (1 / 4 : ℝ) • (V * (CFC.abs A ⊙ CFC.abs B) * V)) ∧
      (∃ V : Matrix (Fin 3) (Fin 3) 𝕜, V.IsSymmetry ∧
        CFC.abs S ≤ T + (1 / 4 : ℝ) • (V * T * V)) ∧
      CFC.abs (A + B + C) ≤
        (3 / 4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) 𝕜) + (CFC.abs A + CFC.abs B + CFC.abs C) := by
  intro A B C S T
  let uA : Matrix (Fin 3) Unit 𝕜 :=
    Matrix.of fun i _ ↦ if i = 0 ∨ i = 1 then (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : 𝕜) else 0
  let uC : Matrix (Fin 3) Unit 𝕜 :=
    Matrix.of fun i _ ↦ if i = 1 ∨ i = 2 then (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : 𝕜) else 0
  have hinv2 : (algebraMap ℝ 𝕜 (Real.sqrt 2))⁻¹ * (algebraMap ℝ 𝕜 (Real.sqrt 2))⁻¹ =
      (1 / 2 : 𝕜) := by
    rw [← mul_inv, ← map_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; norm_num
  have hA_fac : A = uA * uAᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, uA, Matrix.mul_apply, Matrix.single, hinv2]
  have hC_fac : C = uC * uCᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, uC, Matrix.mul_apply, Matrix.single, hinv2]
  have hA_psd : A.PosSemidef := hA_fac ▸ posSemidef_self_mul_conjTranspose uA
  have hC_psd : C.PosSemidef := hC_fac ▸ posSemidef_self_mul_conjTranspose uC
  have hAA : A * A = A := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single] <;> norm_num
  have hCC : C * C = C := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single] <;> norm_num
  have hproj_norm {M : Matrix (Fin 3) (Fin 3) 𝕜} (hMp : M.PosSemidef) (hMM : M * M = M) :
      ‖M‖ ≤ 1 := by
    have hle1 : M ≤ 1 := by
      rw [Matrix.le_iff]
      have hdiff : (1 : Matrix (Fin 3) (Fin 3) 𝕜) - M = (1 - M)ᴴ * (1 - M) := by
        calc (1 : Matrix (Fin 3) (Fin 3) 𝕜) - M = 1 - M - M + M * M := by rw [hMM]; abel
          _ = (1 - M) * (1 - M) := by noncomm_ring
          _ = (1 - M)ᴴ * (1 - M) := by rw [conjTranspose_sub, conjTranspose_one, hMp.isHermitian.eq]
      exact hdiff ▸ posSemidef_conjTranspose_mul_self (1 - M)
    rw [← norm_abs, abs_of_posSemidef hMp]; exact hMp.l2_opNorm_le_one_iff.mpr hle1
  have hA_norm_le : ‖A‖ ≤ 1 := hproj_norm hA_psd hAA
  have hC_norm_le : ‖C‖ ≤ 1 := hproj_norm hC_psd hCC
  have hBBh : B * Bᴴ = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply]
  have hBhB : Bᴴ * B = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_three]
  have hA_star : IsStarNormal A := ⟨by
    change star A * A = A * star A; rw [star_eq_conjTranspose, hA_psd.isHermitian.eq]⟩
  have hB_star : IsStarNormal B := ⟨by
    change star B * B = B * star B; rw [star_eq_conjTranspose, hBhB, hBBh]⟩
  have hC_star : IsStarNormal C := ⟨by
    change star C * C = C * star C; rw [star_eq_conjTranspose, hC_psd.isHermitian.eq]⟩
  have hB_norm_le : ‖B‖ ≤ 1 := by
    have habsB : CFC.abs B = 1 :=
      (PosSemidef.one.eq_abs_of_mul_self_eq (by rw [Matrix.mul_one, hBhB])).symm
    rw [← norm_abs, habsB]; exact PosSemidef.one.l2_opNorm_le_one_iff.mpr le_rfl
  have hS_herm : S.IsHermitian := hA_psd.isHermitian.sub hC_psd.isHermitian
  have hT_herm : T.IsHermitian := hA_psd.isHermitian.add hC_psd.isHermitian
  have hneg : -S ≤ T := by
    rw [Matrix.le_iff, sub_neg_eq_add]
    exact (by rw [two_smul]; simp [T, S] : T + S = (2 : ℝ) • A) ▸ hA_psd.smul (by norm_num)
  have hpos : S ≤ T := by
    rw [Matrix.le_iff]
    exact (by rw [two_smul]; simp [T, S] : T - S = (2 : ℝ) • C) ▸ hC_psd.smul (by norm_num)
  obtain ⟨V₁, hV₁, hschur1⟩ := abs_hadamard_le_of_isStarNormal hA_star hB_star
  obtain ⟨V₂, hV₂, -, hschur2⟩ :=
    half_abs_hadamard_add_conjTranspose_le_isSymmetry_of_isStarNormal hA_star hB_star
  obtain ⟨V₃, hV₃, hinterval⟩ :=
    IsHermitian.abs_le_add_quarter_isSymmetry hS_herm hT_herm hneg hpos
  exact ⟨hA_star, hB_star, hC_star,
    fun h ↦ by have h01 := congrFun (congrFun h 0) 1; simp [B] at h01,
    by simp [A], by simp [B], by simp [C],
    fun h ↦ by
      have h00 := congrFun (congrFun h 0) 0
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_three] at h00,
    fun h ↦ by
      have h02 := congrFun (congrFun h 0) 2
      simp [A, C, Matrix.mul_apply, Fin.sum_univ_three] at h02,
    fun h ↦ by have h01 := congrFun (congrFun h 0) 1; simp [B, C, Matrix.mul_apply] at h01,
    fun h ↦ by
      have h02 := congrFun (congrFun h 0) 2
      simp [S, T, A, C, Matrix.mul_apply, Fin.sum_univ_three] at h02; norm_num at h02,
    hS_herm, hT_herm, hneg, hpos, hA_norm_le, hB_norm_le, hC_norm_le,
    ⟨V₁, hV₁, hschur1⟩, ⟨V₂, hV₂, hschur2⟩, ⟨V₃, hV₃, hinterval⟩,
    abs_add_add_le_three_quarters_add_sum_abs hA_norm_le hB_norm_le hC_norm_le⟩
end JointWitness

end Papers.arxiv_2307_02034
