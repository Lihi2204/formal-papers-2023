module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "A Block Coordinate Descent
   Method for Nonsmooth Composite Optimization under Orthogonality Constraints",
   arXiv:2304.03641, https://arxiv.org/abs/2304.03641. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.StiefelTangent
public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Papers.arxiv_2304_03641.BlockUpdate

import Mathlib.Data.Finset.Powerset

/-!
# Principal Working-Set Submatrices, Stiefel Tangent Projection, and Matrix Semialgebraic KL

This module formalizes the $C_n^k$ working-set combinatorics, principal submatrix vanishing and
Frobenius norm identities, uniqueness of the Frobenius projection onto the Stiefel tangent space,
and the semialgebraic Kurdyka–Łojasiewicz (`KL`) property on matrix spaces from Section 4 and
Appendix A (`\label{app:sect:notations}`) of Ganzhao Yuan, *"A Block Coordinate Descent Method for
Nonsmooth Composite Optimization under Orthogonality Constraints"* (`arXiv:2304.03641v4`).

## Main declarations

* `allKBlocks`, `mem_allKBlocks`, `card_allKBlocks`, `allKBlocks_nonempty`: the finite set of all
  $C_n^k$ strictly increasing working-set embeddings `Fin k ↪o Fin n`.
* `eq_zero_of_forall_blockIndMat_mul_eq_zero`,
  `exists_ne_zero_forall_blockIndMat_one_mul_eq_zero`,
  `sum_allKBlocks_norm_sq_blockIndMat_mul`,
  `sum_allKBlocks_norm_sq_of_diag_eq_zero`: principal submatrix vanishing for $2 \le k \le n$,
  sharpness at $k = 1$, and combinatorial squared Frobenius norm sum across all $k$-element working
  sets.
* `isMinOn_half_norm_sub_sq_stiefelTangentSubspace`,
  `existsUnique_isMinOn_stiefelTangentSubspace`: existence and uniqueness of the Frobenius best
  approximation onto `Matrix.stiefelTangentSubspace X`.
* `matrixFlatCLE`, `IsMatrixSemialgebraicEReal`,
  `isSubdiffKLFun_of_isMatrixSemialgebraicEReal`,
  `exists_concave_power_kl_of_isMatrixSemialgebraicEReal`: continuous linear equivalence
  `(Fin (n * r) → ℝ) ≃L[ℝ] Matrix (Fin n) (Fin r) ℝ`, semialgebraic closure calculus for composite
  Stiefel objectives, and the concave power-profile `KL` inequality.
* `nonvacuity_principalBlocks_fin3_fin2`: concrete non-vacuity witness on
  `Matrix (Fin 3) (Fin 2) ℝ`.

## Source correspondence

Corresponds to `iclr2026_conference.tex` (`arXiv:2304.03641v4`):
* `\label{eq:WWW}` (formerly `\label{eq:zero:W}`, `L1524–1535`) ->
  `eq_zero_of_forall_blockIndMat_mul_eq_zero`,
  `exists_ne_zero_forall_blockIndMat_one_mul_eq_zero`.
* `\label{lemma:WWW}` (`L1621–1656`) ->
  `sum_allKBlocks_norm_sq_blockIndMat_mul`,
  `sum_allKBlocks_norm_sq_of_diag_eq_zero`.
* `\label{lemma:absil}` (`L1668–1681`) ->
  `isMinOn_half_norm_sub_sq_stiefelTangentSubspace`,
  `existsUnique_isMinOn_stiefelTangentSubspace`.
* `\label{prop:KL}` (`L924–939`) ->
  `matrixFlatCLE`, `IsMatrixSemialgebraicEReal`,
  `isMatrixSemialgebraicEReal_const`, `isMatrixSemialgebraicEReal_add`,
  `isMatrixSemialgebraicEReal_charIndicator_stiefelMatrixSet`,
  `isMatrixSemialgebraicEReal_quadratic`, `isMatrixSemialgebraicEReal_entryL1`,
  `isMatrixSemialgebraicEReal_entryL0`, `isMatrixSemialgebraicEReal_nonnegIndicator`,
  `isSubdiffKLFun_of_isMatrixSemialgebraicEReal`,
  `exists_concave_power_kl_of_isMatrixSemialgebraicEReal`.
-/

public section

open Filter Set MvPolynomial
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

namespace Papers.arxiv_2304_03641

/-! ### 1. `k`-Element Working Set Combinations (`allKBlocks`) -/

section AllKBlocks

/-- The finite set of all $C_n^k$ strictly increasing working-set embeddings `Fin k ↪o Fin n`,
obtained from `(Finset.univ : Finset (Fin n)).powersetCard k` via `Finset.orderEmbOfFin`. -/
noncomputable def allKBlocks (n k : ℕ) : Finset (Fin k ↪o Fin n) :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).attach.map
    ⟨fun s ↦ Finset.orderEmbOfFin s.1 (Finset.mem_powersetCard.mp s.2).2,
      fun s₁ s₂ h ↦ Subtype.ext <| by
        have hr := congrArg (fun f : Fin k ↪o Fin n ↦ Set.range f) h
        dsimp only at hr
        rw [Finset.range_orderEmbOfFin, Finset.range_orderEmbOfFin] at hr
        exact Finset.coe_injective hr⟩

/-- Definitional expansion of `allKBlocks`. -/
theorem allKBlocks_def (n k : ℕ) :
    allKBlocks n k =
      ((Finset.univ : Finset (Fin n)).powersetCard k).attach.map
        ⟨fun s ↦ Finset.orderEmbOfFin s.1 (Finset.mem_powersetCard.mp s.2).2,
          fun s₁ s₂ h ↦ Subtype.ext <| by
            have hr := congrArg (fun f : Fin k ↪o Fin n ↦ Set.range f) h
            dsimp only at hr
            rw [Finset.range_orderEmbOfFin, Finset.range_orderEmbOfFin] at hr
            exact Finset.coe_injective hr⟩ := by
  unfold allKBlocks; rfl

/-- Every strictly increasing embedding `B : Fin k ↪o Fin n` belongs to `allKBlocks n k`. -/
@[simp]
theorem mem_allKBlocks (n k : ℕ) (B : Fin k ↪o Fin n) : B ∈ allKBlocks n k := by
  rw [allKBlocks_def, Finset.mem_map]
  let S : Finset (Fin n) := Finset.univ.map B.toEmbedding
  have hS_card : S.card = k := by simp [S]
  have hS_mem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS_card⟩
  refine ⟨⟨S, hS_mem⟩, Finset.mem_attach _ _, ?_⟩
  change Finset.orderEmbOfFin S hS_card = B
  symm
  refine Finset.orderEmbOfFin_unique' hS_card fun i ↦ ?_
  simp [S]

/-- The number of $k$-element working sets in `Fin n` is `Nat.choose n k`. -/
@[simp]
theorem card_allKBlocks (n k : ℕ) : (allKBlocks n k).card = Nat.choose n k := by
  rw [allKBlocks_def, Finset.card_map, Finset.card_attach, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- When `k ≤ n`, `allKBlocks n k` is nonempty. -/
theorem allKBlocks_nonempty {n k : ℕ} (hkn : k ≤ n) : (allKBlocks n k).Nonempty := by
  rw [← Finset.card_pos, card_allKBlocks]
  exact Nat.choose_pos hkn

end AllKBlocks

/-! ### 2. Principal Submatrix Vanishing and Combinatorial Norm Sum -/

section PrincipalSubmatrix

private lemma blockIndMat_transpose_mul_mul_apply {n k : ℕ} (B : Fin k ↪ Fin n)
    (W : Matrix (Fin n) (Fin n) ℝ) (i j : Fin k) :
    ((blockIndMat B)ᵀ * W * blockIndMat B) i j = W (B i) (B j) := by
  have h1 : (blockIndMat B)ᵀ * W * blockIndMat B =
      ((blockIndMat B)ᵀ * ((blockIndMat B)ᵀ * Wᵀ)ᵀ) := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [h1, blockIndMat_transpose_mul_apply, Matrix.transpose_apply,
    blockIndMat_transpose_mul_apply, Matrix.transpose_apply]

/-- If every $k \times k$ principal submatrix $U_{\mathcal{B}}^\top W U_{\mathcal{B}}$ vanishes
for $2 \le k \le n$, then $W = 0$. -/
theorem eq_zero_of_forall_blockIndMat_mul_eq_zero {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ B ∈ allKBlocks n k, (blockIndMat B.toEmbedding)ᵀ * W * blockIndMat B.toEmbedding = 0) :
    W = 0 := by
  ext a b
  rw [Matrix.zero_apply]
  by_cases hab : a = b
  · subst hab
    have hex : ∃ S : Finset (Fin n), a ∈ S ∧ S.card = k := by
      have hk1 : k - 1 ≤ (Finset.univ.erase a).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hk1
      have haT : a ∉ T := fun hmem ↦ (Finset.mem_erase.mp (hT_sub hmem)).1 rfl
      refine ⟨insert a T, Finset.mem_insert_self a T, ?_⟩
      rw [Finset.card_insert_of_notMem haT, hT_card]
      omega
    obtain ⟨S, haS, hS_card⟩ := hex
    let B : Fin k ↪o Fin n := Finset.orderEmbOfFin S hS_card
    have ha_range : a ∈ Set.range B := by
      rw [Finset.range_orderEmbOfFin]
      exact haS
    obtain ⟨i, rfl⟩ := ha_range
    have h0 := congr_fun (congr_fun (hW B (mem_allKBlocks n k B)) i) i
    rwa [blockIndMat_transpose_mul_mul_apply, Matrix.zero_apply] at h0
  · have hex : ∃ S : Finset (Fin n), a ∈ S ∧ b ∈ S ∧ S.card = k := by
      have hk2 : k - 2 ≤ ((Finset.univ.erase a).erase b).card := by
        have hb_mem : b ∈ Finset.univ.erase a :=
          Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
        rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hk2
      have hbT : b ∉ T := fun hmem ↦ (Finset.mem_erase.mp (hT_sub hmem)).1 rfl
      have haT : a ∉ T := fun hmem ↦
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hT_sub hmem))).1 rfl
      refine ⟨insert a (insert b T), Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
      have ha_ins : a ∉ insert b T := by simp [hab, haT]
      rw [Finset.card_insert_of_notMem ha_ins, Finset.card_insert_of_notMem hbT, hT_card]
      omega
    obtain ⟨S, haS, hbS, hS_card⟩ := hex
    let B : Fin k ↪o Fin n := Finset.orderEmbOfFin S hS_card
    have ha_range : a ∈ Set.range B := by rw [Finset.range_orderEmbOfFin]; exact haS
    have hb_range : b ∈ Set.range B := by rw [Finset.range_orderEmbOfFin]; exact hbS
    obtain ⟨i, rfl⟩ := ha_range
    obtain ⟨j, rfl⟩ := hb_range
    have h0 := congr_fun (congr_fun (hW B (mem_allKBlocks n k B)) i) j
    rwa [blockIndMat_transpose_mul_mul_apply, Matrix.zero_apply] at h0

/-- Sharpness of the hypothesis `2 ≤ k`: for `n = 2` and `k = 1`, there exists a nonzero matrix
`W : Matrix (Fin 2) (Fin 2) ℝ` whose `1 × 1` principal submatrices all vanish. -/
theorem exists_ne_zero_forall_blockIndMat_one_mul_eq_zero :
    ∃ W : Matrix (Fin 2) (Fin 2) ℝ, W ≠ 0 ∧
      ∀ B ∈ allKBlocks 2 1,
        (blockIndMat B.toEmbedding)ᵀ * W * blockIndMat B.toEmbedding = 0 := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  refine ⟨W, ?_, fun B _ ↦ ?_⟩
  · intro h0
    have h01 := congr_fun (congr_fun h0 0) 1
    simp [W] at h01
  · ext i j
    fin_cases i; fin_cases j
    rw [blockIndMat_transpose_mul_mul_apply]
    simp [W]

private lemma card_filter_mem_powersetCard {n k : ℕ} (hk : 1 ≤ k) (a : Fin n) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S ↦ a ∈ S)).card =
      Nat.choose (n - 1) (k - 1) := by
  have heq : ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S ↦ a ∈ S) =
      ((Finset.univ.erase a).powersetCard (k - 1)).image (insert a) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨hcard, haS⟩
      refine ⟨S.erase a, ⟨fun x hx ↦ Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩, ?_⟩, Finset.insert_erase haS⟩
      rw [Finset.card_erase_of_mem haS, hcard]
    · rintro ⟨T, ⟨hT_sub, hT_card⟩, rfl⟩
      have haT : a ∉ T := fun h ↦ (Finset.mem_erase.mp (hT_sub h)).1 rfl
      refine ⟨?_, Finset.mem_insert_self a T⟩
      rw [Finset.card_insert_of_notMem haT, hT_card]
      omega
  rw [heq, Finset.card_image_of_injOn]
  · rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
  · intro S₁ h₁ S₂ h₂ hins
    have ha₁ : a ∉ S₁ := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp h₁).1 h)).1 rfl
    have ha₂ : a ∉ S₂ := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp h₂).1 h)).1 rfl
    have her := congrArg (fun U ↦ U.erase a) hins
    rwa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] at her

private lemma card_filter_mem_pair_powersetCard {n k : ℕ} (hk : 2 ≤ k) {a b : Fin n}
    (hab : a ≠ b) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S ↦ a ∈ S ∧ b ∈ S)).card =
      Nat.choose (n - 2) (k - 2) := by
  let U : Finset (Fin n) := (Finset.univ.erase a).erase b
  have heq : ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S ↦ a ∈ S ∧ b ∈ S) =
      (U.powersetCard (k - 2)).image (fun T ↦ insert a (insert b T)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨hcard, haS, hbS⟩
      refine ⟨(S.erase a).erase b, ⟨?_, ?_⟩, ?_⟩
      · intro x hx
        have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
        have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
        exact Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩⟩
      · have hb_er : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbS⟩
        rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem haS, hcard]
        omega
      · have hb_er : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbS⟩
        rw [Finset.insert_erase hb_er, Finset.insert_erase haS]
    · rintro ⟨T, ⟨hT_sub, hT_card⟩, rfl⟩
      have hbT : b ∉ T := fun h ↦ (Finset.mem_erase.mp (hT_sub h)).1 rfl
      have haT : a ∉ T := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hT_sub h))).1 rfl
      have ha_ins : a ∉ insert b T := by simp [hab, haT]
      refine ⟨?_, Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      rw [Finset.card_insert_of_notMem ha_ins, Finset.card_insert_of_notMem hbT, hT_card]
      omega
  rw [heq, Finset.card_image_of_injOn]
  · have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem hb_mem,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    congr 1
  · intro S₁ h₁ S₂ h₂ hins
    have hb₁ : b ∉ S₁ := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp h₁).1 h)).1 rfl
    have ha₁ : a ∉ S₁ := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase ((Finset.mem_powersetCard.mp h₁).1 h))).1 rfl
    have hb₂ : b ∉ S₂ := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp h₂).1 h)).1 rfl
    have ha₂ : a ∉ S₂ := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase ((Finset.mem_powersetCard.mp h₂).1 h))).1 rfl
    have ha_ins₁ : a ∉ insert b S₁ := by simp [hab, ha₁]
    have ha_ins₂ : a ∉ insert b S₂ := by simp [hab, ha₂]
    have her := congrArg (fun V ↦ (V.erase a).erase b) hins
    rwa [Finset.erase_insert ha_ins₁, Finset.erase_insert hb₁,
      Finset.erase_insert ha_ins₂, Finset.erase_insert hb₂] at her

private lemma frobenius_norm_sq_eq_sum_sq {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin p, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

private lemma norm_sq_blockIndMat_mul_orderEmbOfFin {n k : ℕ} {S : Finset (Fin n)}
    (hS : S.card = k) (W : Matrix (Fin n) (Fin n) ℝ) :
    ‖(blockIndMat (Finset.orderEmbOfFin S hS).toEmbedding)ᵀ * W *
        blockIndMat (Finset.orderEmbOfFin S hS).toEmbedding‖ ^ 2 =
      ∑ a ∈ S, ∑ b ∈ S, (W a b) ^ 2 := by
  let B := Finset.orderEmbOfFin S hS
  have hmap : S = Finset.univ.map B.toEmbedding := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    change x ∈ S ↔ ∃ i, B i = x
    rw [← Set.mem_range, Finset.range_orderEmbOfFin, Finset.mem_coe]
  rw [frobenius_norm_sq_eq_sum_sq]
  conv_rhs => rw [hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [blockIndMat_transpose_mul_mul_apply]

/-- Combinatorial squared Frobenius norm sum across all $C_n^k$ working sets (`2 ≤ k ≤ n`):
$$\sum_{\mathcal{B}} \|U_{\mathcal{B}}^\top W U_{\mathcal{B}}\|_F^2 =
\binom{n-2}{k-2} \sum_{i} \sum_{j \ne i} W_{ij}^2 +
\frac{k}{n} \binom{n}{k} \sum_{i} W_{ii}^2.$$ -/
theorem sum_allKBlocks_norm_sq_blockIndMat_mul {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    ∑ B ∈ allKBlocks n k, ‖(blockIndMat B.toEmbedding)ᵀ * W * blockIndMat B.toEmbedding‖ ^ 2 =
      (Nat.choose (n - 2) (k - 2) : ℝ) * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (W i j) ^ 2) +
        ((k : ℝ) / (n : ℝ)) * (Nat.choose n k : ℝ) * (∑ i : Fin n, (W i i) ^ 2) := by
  set P := (Finset.univ : Finset (Fin n)).powersetCard k
  have hsum_P : ∑ B ∈ allKBlocks n k,
        ‖(blockIndMat B.toEmbedding)ᵀ * W * blockIndMat B.toEmbedding‖ ^ 2 =
      ∑ S ∈ P, ∑ a ∈ S, ∑ b ∈ S, (W a b) ^ 2 := by
    rw [allKBlocks_def, Finset.sum_map]
    conv_rhs => rw [← Finset.sum_attach P]
    exact Finset.sum_congr rfl fun s _ ↦
      norm_sq_blockIndMat_mul_orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2 W
  have hswap : ∑ S ∈ P, ∑ a ∈ S, ∑ b ∈ S, (W a b) ^ 2 =
      ∑ a : Fin n, ∑ b : Fin n,
        ((P.filter (fun S ↦ a ∈ S ∧ b ∈ S)).card : ℝ) * (W a b) ^ 2 := by
    have h1 : ∀ S ∈ P, (∑ a ∈ S, ∑ b ∈ S, (W a b) ^ 2) =
        ∑ a : Fin n, ∑ b : Fin n, (if a ∈ S ∧ b ∈ S then (W a b) ^ 2 else 0) := fun S _ ↦ by
      have hSa : Finset.univ.filter (fun a ↦ a ∈ S) = S := by ext x; simp
      have hinner : ∀ a ∈ S, (∑ b ∈ S, (W a b) ^ 2) =
          ∑ b : Fin n, (if a ∈ S ∧ b ∈ S then (W a b) ^ 2 else 0) := fun a ha ↦ by
        simp only [ha, true_and]
        rw [← Finset.sum_filter, hSa]
      rw [Finset.sum_congr rfl hinner]
      conv_lhs => rw [← hSa]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a ∈ S <;> simp [ha]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [Finset.sum_ite]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hchoose_diag : ((Nat.choose (n - 1) (k - 1) : ℕ) : ℝ) =
      ((k : ℝ) / (n : ℝ)) * (Nat.choose n k : ℝ) := by
    have hnat : n * Nat.choose (n - 1) (k - 1) = k * Nat.choose n k := by
      have hn1 : n - 1 + 1 = n := by omega
      have hk1 : k - 1 + 1 = k := by omega
      have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      rw [hn1, hk1] at h
      linarith
    have hreal : (n : ℝ) * (Nat.choose (n - 1) (k - 1) : ℝ) =
        (k : ℝ) * (Nat.choose n k : ℝ) := by exact_mod_cast hnat
    field_simp [hn_pos.ne']
    linarith
  rw [hsum_P, hswap]
  have hsplit : ∀ a : Fin n,
      (∑ b : Fin n, ((P.filter (fun S ↦ a ∈ S ∧ b ∈ S)).card : ℝ) * (W a b) ^ 2) =
        (Nat.choose (n - 2) (k - 2) : ℝ) * (∑ b ∈ Finset.univ.erase a, (W a b) ^ 2) +
          ((k : ℝ) / (n : ℝ)) * (Nat.choose n k : ℝ) * (W a a) ^ 2 := fun a ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), add_comm]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      rw [card_filter_mem_pair_powersetCard hk hab]
    · have hfilt : P.filter (fun S ↦ a ∈ S ∧ a ∈ S) = P.filter (fun S ↦ a ∈ S) := by
        ext S; simp
      rw [hfilt, card_filter_mem_powersetCard (by omega) a, hchoose_diag]
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Zero-diagonal specialization of `sum_allKBlocks_norm_sq_blockIndMat_mul`: when
`∀ i, W i i = 0` (in particular when `W` is skew-symmetric),
$$\sum_{\mathcal{B}} \|U_{\mathcal{B}}^\top W U_{\mathcal{B}}\|_F^2 =
\binom{n-2}{k-2} \|W\|_F^2.$$ -/
theorem sum_allKBlocks_norm_sq_of_diag_eq_zero {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hdiag : ∀ i : Fin n, W i i = 0) :
    ∑ B ∈ allKBlocks n k, ‖(blockIndMat B.toEmbedding)ᵀ * W * blockIndMat B.toEmbedding‖ ^ 2 =
      (Nat.choose (n - 2) (k - 2) : ℝ) * ‖W‖ ^ 2 := by
  rw [sum_allKBlocks_norm_sq_blockIndMat_mul hk hkn W, frobenius_norm_sq_eq_sum_sq]
  have hdiag_sum : ∑ i : Fin n, (W i i) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hdiag i, zero_pow two_ne_zero]
  have hoff : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (W i j) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, (W i j) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i, zero_pow two_ne_zero, zero_add]
  rw [hdiag_sum, mul_zero, add_zero, hoff]

end PrincipalSubmatrix

/-! ### 3. Unique Frobenius Projection onto the Stiefel Tangent Space -/

section StiefelTangentProjection

private lemma norm_sub_sq_stiefelTangentProj_add {n r : ℕ} {X : Matrix (Fin n) (Fin r) ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) (G Y : Matrix (Fin n) (Fin r) ℝ)
    (hY : Y ∈ Matrix.stiefelTangentSubspace X) :
    ‖Y - G‖ ^ 2 = ‖Y - Matrix.stiefelTangentProj X G‖ ^ 2 +
      ‖Matrix.stiefelTangentProj X G - G‖ ^ 2 := by
  set Ybar := Matrix.stiefelTangentProj X G
  have htan : Y - Ybar ∈ Matrix.stiefelTangentSubspace X :=
    (Matrix.stiefelTangentSubspace X).sub_mem hY
      (Matrix.stiefelTangentProj_mem_stiefelTangentSubspace hX G)
  have hnorm : G - Ybar ∈ Matrix.stiefelNormalSubspace X :=
    Matrix.sub_stiefelTangentProj_mem_stiefelNormalSubspace X G
  have horth : ⟪Y - Ybar, Ybar - G⟫_ℝ = 0 := by
    rw [show Ybar - G = -(G - Ybar) by abel, inner_neg_right,
      Matrix.inner_eq_zero_of_mem_stiefelTangentSubspace_of_mem_stiefelNormalSubspace htan hnorm,
      neg_zero]
  have hsplit : Y - G = (Y - Ybar) + (Ybar - G) := by abel
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]

/-- For `X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)` and any `G : Matrix (Fin n) (Fin r) ℝ`,
`Matrix.stiefelTangentProj X G` minimizes `Y ↦ (1 / 2) * ‖Y - G‖ ^ 2` over
`Matrix.stiefelTangentSubspace X`. -/
theorem isMinOn_half_norm_sub_sq_stiefelTangentSubspace {n r : ℕ}
    {X : Matrix (Fin n) (Fin r) ℝ} (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (G : Matrix (Fin n) (Fin r) ℝ) :
    IsMinOn (fun Y : Matrix (Fin n) (Fin r) ℝ ↦ (1 / 2 : ℝ) * ‖Y - G‖ ^ 2)
      (Matrix.stiefelTangentSubspace X : Set (Matrix (Fin n) (Fin r) ℝ))
      (Matrix.stiefelTangentProj X G) := by
  intro Y hY
  change (1 / 2 : ℝ) * ‖Matrix.stiefelTangentProj X G - G‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖Y - G‖ ^ 2
  rw [norm_sub_sq_stiefelTangentProj_add hX G Y hY]
  have hnn : 0 ≤ ‖Y - Matrix.stiefelTangentProj X G‖ ^ 2 := sq_nonneg _
  linarith

/-- For `X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)` and any `G : Matrix (Fin n) (Fin r) ℝ`,
`Matrix.stiefelTangentProj X G` (equal to `G - X * ((1 / 2) • (Xᵀ * G + Gᵀ * X))`) is the unique
element of `Matrix.stiefelTangentSubspace X` minimizing `Y ↦ (1 / 2) * ‖Y - G‖ ^ 2` on
`Matrix.stiefelTangentSubspace X`. -/
theorem existsUnique_isMinOn_stiefelTangentSubspace {n r : ℕ}
    {X : Matrix (Fin n) (Fin r) ℝ} (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (G : Matrix (Fin n) (Fin r) ℝ) :
    ∃! Ybar : Matrix (Fin n) (Fin r) ℝ,
      Ybar ∈ Matrix.stiefelTangentSubspace X ∧
        IsMinOn (fun Y : Matrix (Fin n) (Fin r) ℝ ↦ (1 / 2 : ℝ) * ‖Y - G‖ ^ 2)
          (Matrix.stiefelTangentSubspace X : Set (Matrix (Fin n) (Fin r) ℝ)) Ybar ∧
        Ybar = G - X * ((1 / 2 : ℝ) • (Xᵀ * G + Gᵀ * X)) := by
  refine ⟨Matrix.stiefelTangentProj X G,
    ⟨Matrix.stiefelTangentProj_mem_stiefelTangentSubspace hX G,
      isMinOn_half_norm_sub_sq_stiefelTangentSubspace hX G,
      Matrix.stiefelTangentProj_eq_sub_symm X G⟩, ?_⟩
  rintro Y ⟨hY_mem, hY_min, _⟩
  have hle : (1 / 2 : ℝ) * ‖Y - G‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖Matrix.stiefelTangentProj X G - G‖ ^ 2 :=
    hY_min (Matrix.stiefelTangentProj_mem_stiefelTangentSubspace hX G)
  rw [norm_sub_sq_stiefelTangentProj_add hX G Y hY_mem] at hle
  have hsq0 : ‖Y - Matrix.stiefelTangentProj X G‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

end StiefelTangentProjection

/-! ### 4. Semialgebraic Kurdyka–Łojasiewicz Property on Matrix Spaces -/

section MatrixSemialgebraicKL

attribute [local instance] Matrix.frobeniusNormedSpace

/-- Continuous linear equivalence `(Fin (n * r) → ℝ) ≃L[ℝ] Matrix (Fin n) (Fin r) ℝ` equipping
the codomain with `Matrix.Norms.Frobenius` via `finProdFinEquiv : Fin n × Fin r ≃ Fin (n * r)`. -/
noncomputable def matrixFlatCLE (n r : ℕ) :
    (Fin (n * r) → ℝ) ≃L[ℝ] Matrix (Fin n) (Fin r) ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))
      invFun := fun X k ↦ X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      left_inv := fun v ↦ funext fun k ↦ by
        change v (finProdFinEquiv (finProdFinEquiv.symm k)) = v k
        rw [finProdFinEquiv.apply_symm_apply]
      right_inv := fun X ↦ Matrix.ext fun i j ↦ by simp
      map_add' := fun _ _ ↦ Matrix.ext fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ Matrix.ext fun _ _ ↦ rfl }

/-- Definitional expansion of `matrixFlatCLE`. -/
theorem matrixFlatCLE_def (n r : ℕ) :
    matrixFlatCLE n r =
      LinearEquiv.toContinuousLinearEquiv
        { toFun := fun v ↦ Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))
          invFun := fun X k ↦ X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
          left_inv := fun v ↦ funext fun k ↦ by
            change v (finProdFinEquiv (finProdFinEquiv.symm k)) = v k
            rw [finProdFinEquiv.apply_symm_apply]
          right_inv := fun X ↦ Matrix.ext fun i j ↦ by simp
          map_add' := fun _ _ ↦ Matrix.ext fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ Matrix.ext fun _ _ ↦ rfl } := by
  unfold matrixFlatCLE; rfl

/-- Entrywise evaluation of `matrixFlatCLE` on vectors. -/
@[simp, grind =]
theorem matrixFlatCLE_apply {n r : ℕ} (v : Fin (n * r) → ℝ) (i : Fin n) (j : Fin r) :
    matrixFlatCLE n r v i j = v (finProdFinEquiv (i, j)) := by
  unfold matrixFlatCLE; rfl

/-- Evaluation of `(matrixFlatCLE n r).symm` on matrices. -/
@[simp, grind =]
theorem matrixFlatCLE_symm_apply {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (k : Fin (n * r)) :
    (matrixFlatCLE n r).symm X k =
      X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  unfold matrixFlatCLE; rfl

private lemma norm_matrixFlatCLE_le {n r : ℕ} (v : Fin (n * r) → ℝ) :
    ‖matrixFlatCLE n r v‖ ≤ Real.sqrt (n * r) * ‖v‖ := by
  have hsq : ‖matrixFlatCLE n r v‖ ^ 2 ≤ (Real.sqrt (n * r) * ‖v‖) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, mul_pow, Real.sq_sqrt (by positivity)]
    calc (∑ i : Fin n, ∑ j : Fin r, (matrixFlatCLE n r v i j) ^ 2)
        ≤ ∑ _i : Fin n, ∑ _j : Fin r, ‖v‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hij : |v (finProdFinEquiv (i, j))| ≤ ‖v‖ := by
            simpa only [Real.norm_eq_abs] using norm_le_pi_norm v (finProdFinEquiv (i, j))
          rw [matrixFlatCLE_apply]
          exact (sq_abs (v (finProdFinEquiv (i, j)))).symm.trans_le
            (pow_le_pow_left₀ (abs_nonneg _) hij 2)
      _ = (n : ℝ) * (r : ℝ) * ‖v‖ ^ 2 := by simp [nsmul_eq_mul, mul_assoc]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- An extended-real functional `Φ : Matrix (Fin n) (Fin r) ℝ → EReal` is *matrix-semialgebraic*
if its coordinate pullback `Φ ∘ matrixFlatCLE n r` is `VariationalAnalysis.IsSemialgebraicEReal`. -/
def IsMatrixSemialgebraicEReal {n r : ℕ} (Φ : Matrix (Fin n) (Fin r) ℝ → EReal) : Prop :=
  VariationalAnalysis.IsSemialgebraicEReal (Φ ∘ matrixFlatCLE n r)

/-- Definitional expansion of `IsMatrixSemialgebraicEReal`. -/
theorem isMatrixSemialgebraicEReal_def {n r : ℕ} (Φ : Matrix (Fin n) (Fin r) ℝ → EReal) :
    IsMatrixSemialgebraicEReal Φ =
      VariationalAnalysis.IsSemialgebraicEReal (Φ ∘ matrixFlatCLE n r) := by
  unfold IsMatrixSemialgebraicEReal; rfl

/-- Simplification equivalence for `IsMatrixSemialgebraicEReal`. -/
@[simp, grind =]
theorem isMatrixSemialgebraicEReal_iff {n r : ℕ} {Φ : Matrix (Fin n) (Fin r) ℝ → EReal} :
    IsMatrixSemialgebraicEReal Φ ↔
      VariationalAnalysis.IsSemialgebraicEReal (Φ ∘ matrixFlatCLE n r) := by
  unfold IsMatrixSemialgebraicEReal; exact Iff.rfl

/-- Every constant finite functional on `Matrix (Fin n) (Fin r) ℝ` is matrix-semialgebraic. -/
theorem isMatrixSemialgebraicEReal_const {n r : ℕ} (c : ℝ) :
    IsMatrixSemialgebraicEReal (fun _ : Matrix (Fin n) (Fin r) ℝ ↦ (c : EReal)) := by
  rw [isMatrixSemialgebraicEReal_iff]
  exact VariationalAnalysis.isSemialgebraicEReal_const c

/-- Pointwise sums of matrix-semialgebraic extended-real functionals are matrix-semialgebraic. -/
theorem isMatrixSemialgebraicEReal_add {n r : ℕ}
    {Φ₁ Φ₂ : Matrix (Fin n) (Fin r) ℝ → EReal}
    (h₁ : IsMatrixSemialgebraicEReal Φ₁) (h₂ : IsMatrixSemialgebraicEReal Φ₂) :
    IsMatrixSemialgebraicEReal (fun X ↦ Φ₁ X + Φ₂ X) := by
  rw [isMatrixSemialgebraicEReal_iff] at h₁ h₂ ⊢
  exact VariationalAnalysis.isSemialgebraicEReal_add h₁ h₂

/-- The characteristic indicator of `Matrix.stiefelMatrixSet (Fin n) (Fin r)` is
matrix-semialgebraic. -/
theorem isMatrixSemialgebraicEReal_charIndicator_stiefelMatrixSet (n r : ℕ) :
    IsMatrixSemialgebraicEReal
      (VariationalAnalysis.charIndicator (Matrix.stiefelMatrixSet (Fin n) (Fin r))) := by
  rw [isMatrixSemialgebraicEReal_iff]
  have hcomp : VariationalAnalysis.charIndicator (Matrix.stiefelMatrixSet (Fin n) (Fin r)) ∘
      matrixFlatCLE n r =
      VariationalAnalysis.charIndicator
        ((matrixFlatCLE n r) ⁻¹' Matrix.stiefelMatrixSet (Fin n) (Fin r)) := by
    ext v
    by_cases hv : matrixFlatCLE n r v ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)
    · simp [VariationalAnalysis.charIndicator_of_mem, hv]
    · simp [VariationalAnalysis.charIndicator_of_notMem, hv]
  rw [hcomp]
  refine VariationalAnalysis.isSemialgebraicEReal_charIndicator ?_
  convert (Matrix.isSemialgebraic_stiefelMatrixSet (Fin n) (Fin r)).preimage_comp
      (finProdFinEquiv : Fin n × Fin r ≃ Fin (n * r)) using 1
  ext v
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have hmat : Matrix.of (Function.curry (v ∘ finProdFinEquiv)) = matrixFlatCLE n r v := by
    ext i j; rfl
  rw [hmat]

/-- Every quadratic-linear-constant functional
`X ↦ ((1 / 2) * weightedNormSq H X + ⟪E, X⟫_ℝ + c₀ : EReal)` on `Matrix (Fin n) (Fin r) ℝ` is
matrix-semialgebraic. -/
theorem isMatrixSemialgebraicEReal_quadratic {n r : ℕ}
    (H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ) (E : Matrix (Fin n) (Fin r) ℝ) (c₀ : ℝ) :
    IsMatrixSemialgebraicEReal
      (fun X : Matrix (Fin n) (Fin r) ℝ ↦
        (((1 / 2 : ℝ) * weightedNormSq H X + ⟪E, X⟫_ℝ + c₀ : ℝ) : EReal)) := by
  rw [isMatrixSemialgebraicEReal_iff]
  let idx : Fin r × Fin n → Fin (n * r) := fun p ↦ finProdFinEquiv (p.2, p.1)
  let P : MvPolynomial (Fin (n * r)) ℝ :=
    C (1 / 2 : ℝ) *
        (∑ p : Fin r × Fin n, ∑ q : Fin r × Fin n, C (H p q) * X (idx p) * X (idx q)) +
      (∑ i : Fin n, ∑ j : Fin r, C (E i j) * X (finProdFinEquiv (i, j))) +
      C c₀
  convert VariationalAnalysis.isSemialgebraicEReal_mvPolynomial P using 1
  ext v
  simp only [Function.comp_apply, EReal.coe_eq_coe_iff, P, map_add, map_mul, map_sum, eval_C,
    eval_X]
  congr 1; congr 1
  · congr 1
    rw [weightedNormSq_def, dotProduct]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Matrix.vec, matrixFlatCLE_apply, idx]
    ring
  · rw [Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp [matrixFlatCLE_apply]

private lemma isSemialgebraicEReal_abs_coord {m : ℕ} (lam₀ : ℝ) (k : Fin m) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun v : Fin m → ℝ ↦ ((lam₀ * |v k| : ℝ) : EReal)) := by
  refine VariationalAnalysis.isSemialgebraicEReal_coe ?_
  rw [← TauCeti.isSemialgebraicOn_univ]
  let S : Set (Fin m → ℝ) := {v | 0 ≤ v k}
  have hS : TauCeti.IsSemialgebraic S := by
    convert TauCeti.isSemialgebraic_eval_nonneg (X k : MvPolynomial (Fin m) ℝ) using 1
    ext v; simp [S]
  have hf₁ : TauCeti.IsSemialgebraicOn
      (fun (v : Fin m → ℝ) (_ : Unit) ↦ eval v (C lam₀ * X k)) (univ ∩ S) :=
    TauCeti.isSemialgebraicOn_eval (fun _ : Unit ↦ C lam₀ * X k)
      (TauCeti.isSemialgebraic_univ.inter hS)
  have hf₂ : TauCeti.IsSemialgebraicOn
      (fun (v : Fin m → ℝ) (_ : Unit) ↦ eval v (C (-lam₀) * X k)) (univ \ S) :=
    TauCeti.isSemialgebraicOn_eval (fun _ : Unit ↦ C (-lam₀) * X k)
      (TauCeti.isSemialgebraic_univ.sdiff hS)
  refine TauCeti.IsSemialgebraicOn.glue hf₁ hf₂
    (fun v hv ↦ funext fun _ ↦ ?_) (fun v hv ↦ funext fun _ ↦ ?_)
  · have hnn : 0 ≤ v k := hv.2
    simp [abs_of_nonneg hnn]
  · have hneg : v k < 0 := not_le.mp hv.2
    simp only [map_mul, eval_C, eval_X, abs_of_neg hneg]
    ring

private lemma isSemialgebraicEReal_l0_coord {m : ℕ} (lam₀ : ℝ) (k : Fin m) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun v : Fin m → ℝ ↦ ((lam₀ * (if v k = 0 then (0 : ℝ) else 1) : ℝ) : EReal)) := by
  refine VariationalAnalysis.isSemialgebraicEReal_coe ?_
  rw [← TauCeti.isSemialgebraicOn_univ]
  let S : Set (Fin m → ℝ) := {v | v k = 0}
  have hS : TauCeti.IsSemialgebraic S := by
    convert TauCeti.isSemialgebraic_eval_eq_zero (X k : MvPolynomial (Fin m) ℝ) using 1
    ext v; simp [S]
  have hf₁ : TauCeti.IsSemialgebraicOn
      (fun (v : Fin m → ℝ) (_ : Unit) ↦ eval v (0 : MvPolynomial (Fin m) ℝ)) (univ ∩ S) :=
    TauCeti.isSemialgebraicOn_eval (fun _ : Unit ↦ 0) (TauCeti.isSemialgebraic_univ.inter hS)
  have hf₂ : TauCeti.IsSemialgebraicOn
      (fun (v : Fin m → ℝ) (_ : Unit) ↦ eval v (C lam₀ : MvPolynomial (Fin m) ℝ)) (univ \ S) :=
    TauCeti.isSemialgebraicOn_eval (fun _ : Unit ↦ C lam₀) (TauCeti.isSemialgebraic_univ.sdiff hS)
  refine TauCeti.IsSemialgebraicOn.glue hf₁ hf₂
    (fun v hv ↦ funext fun _ ↦ ?_) (fun v hv ↦ funext fun _ ↦ ?_)
  · have h0 : v k = 0 := hv.2
    simp [h0]
  · have hne : v k ≠ 0 := hv.2
    simp [hne]

private lemma isSemialgebraicEReal_finset_sum {m : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → (Fin m → ℝ) → ℝ}
    (hf : ∀ a ∈ s, VariationalAnalysis.IsSemialgebraicEReal (fun v ↦ (f a v : EReal))) :
    VariationalAnalysis.IsSemialgebraicEReal (fun v ↦ ((∑ a ∈ s, f a v : ℝ) : EReal)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, EReal.coe_zero] using
      VariationalAnalysis.isSemialgebraicEReal_const (n := m) 0
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    convert VariationalAnalysis.isSemialgebraicEReal_add h1 h2 using 1
    ext v
    rw [Finset.sum_insert ha, EReal.coe_add]

/-- The entrywise $\ell_1$ regularizer `X ↦ ((lam₀ * ∑ i, ∑ j, |X i j| : ℝ) : EReal)` is
matrix-semialgebraic. -/
theorem isMatrixSemialgebraicEReal_entryL1 {n r : ℕ} (lam₀ : ℝ) :
    IsMatrixSemialgebraicEReal
      (fun X : Matrix (Fin n) (Fin r) ℝ ↦ ((lam₀ * ∑ i, ∑ j, |X i j| : ℝ) : EReal)) := by
  rw [isMatrixSemialgebraicEReal_iff]
  convert isSemialgebraicEReal_finset_sum Finset.univ
      (fun (k : Fin (n * r)) _ ↦ isSemialgebraicEReal_abs_coord lam₀ k) using 1
  ext v
  simp only [Function.comp_apply, EReal.coe_eq_coe_iff]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum, matrixFlatCLE_apply, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv _ _ fun ⟨_, _⟩ ↦ rfl

/-- The entrywise $\ell_0$ regularizer
`X ↦ ((lam₀ * ∑ i, ∑ j, (if X i j = 0 then 0 else 1) : ℝ) : EReal)` is matrix-semialgebraic. -/
theorem isMatrixSemialgebraicEReal_entryL0 {n r : ℕ} (lam₀ : ℝ) :
    IsMatrixSemialgebraicEReal
      (fun X : Matrix (Fin n) (Fin r) ℝ ↦
        ((lam₀ * ∑ i, ∑ j, (if X i j = 0 then (0 : ℝ) else 1) : ℝ) : EReal)) := by
  rw [isMatrixSemialgebraicEReal_iff]
  convert isSemialgebraicEReal_finset_sum Finset.univ
      (fun (k : Fin (n * r)) _ ↦ isSemialgebraicEReal_l0_coord lam₀ k) using 1
  ext v
  simp only [Function.comp_apply, EReal.coe_eq_coe_iff]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum, matrixFlatCLE_apply, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv _ _ fun ⟨_, _⟩ ↦ rfl

/-- The characteristic indicator of the entrywise nonnegativity cone
`{X : Matrix (Fin n) (Fin r) ℝ | ∀ i j, 0 ≤ X i j}` is matrix-semialgebraic. -/
theorem isMatrixSemialgebraicEReal_nonnegIndicator (n r : ℕ) :
    IsMatrixSemialgebraicEReal
      (VariationalAnalysis.charIndicator {X : Matrix (Fin n) (Fin r) ℝ | ∀ i j, 0 ≤ X i j}) := by
  rw [isMatrixSemialgebraicEReal_iff]
  have hcomp :
      VariationalAnalysis.charIndicator {X : Matrix (Fin n) (Fin r) ℝ | ∀ i j, 0 ≤ X i j} ∘
        matrixFlatCLE n r =
      VariationalAnalysis.charIndicator {v : Fin (n * r) → ℝ | ∀ k, 0 ≤ v k} := by
    ext v
    have hmem : (∀ i j, 0 ≤ matrixFlatCLE n r v i j) ↔ ∀ k, 0 ≤ v k := by
      refine ⟨fun h k ↦ ?_, fun h i j ↦ h (finProdFinEquiv (i, j))⟩
      have hk := h (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      rw [matrixFlatCLE_apply] at hk
      change 0 ≤ v (finProdFinEquiv (finProdFinEquiv.symm k)) at hk
      rwa [finProdFinEquiv.apply_symm_apply] at hk
    by_cases hv : ∀ k, 0 ≤ v k
    · have hv' : matrixFlatCLE n r v ∈ {X : Matrix (Fin n) (Fin r) ℝ | ∀ i j, 0 ≤ X i j} :=
        hmem.mpr hv
      simp [VariationalAnalysis.charIndicator_of_mem, hv, hv']
    · have hv' : matrixFlatCLE n r v ∉ {X : Matrix (Fin n) (Fin r) ℝ | ∀ i j, 0 ≤ X i j} :=
        fun h ↦ hv (hmem.mp h)
      simp [VariationalAnalysis.charIndicator_of_notMem, hv, hv']
  rw [hcomp]
  refine VariationalAnalysis.isSemialgebraicEReal_charIndicator ?_
  convert TauCeti.IsSemialgebraic.iInter
      (fun k : Fin (n * r) ↦
        TauCeti.isSemialgebraic_eval_nonneg (X k : MvPolynomial (Fin (n * r)) ℝ)) using 1
  ext v; simp

/-- Every matrix-semialgebraic extended-real functional on `Matrix (Fin n) (Fin r) ℝ` is a
subdifferential Kurdyka–Łojasiewicz function. -/
theorem isSubdiffKLFun_of_isMatrixSemialgebraicEReal {n r : ℕ}
    {Φ : Matrix (Fin n) (Fin r) ℝ → EReal} (hΦ : IsMatrixSemialgebraicEReal Φ) :
    VariationalAnalysis.IsSubdiffKLFun Φ := by
  rw [isMatrixSemialgebraicEReal_iff] at hΦ
  exact VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp (matrixFlatCLE n r) hΦ

/-- **Semialgebraic Kurdyka–Łojasiewicz Property on Matrix Spaces (Power Profile)**:
for any matrix-semialgebraic functional `Φ : Matrix (Fin n) (Fin r) ℝ → EReal` and any point
`X : Matrix (Fin n) (Fin r) ℝ` in its domain (`Φ X ≠ ⊤`), there exist an exponent
`σ ∈ Set.Ico (0 : ℝ) 1`, a constant `c > 0`, a horizon `η > 0`, and a neighborhood `Υ ∈ 𝓝 X`
such that the power profile `φ := fun t : ℝ ↦ c * t ^ (1 - σ)` is continuous and concave on
`Set.Ico 0 η` (and `TauCeti.IsDesingularizingOn η φ`), and for every `X' ∈ Υ` with finite value
`(Φ X').toReal ∈ Set.Ioo (Φ X).toReal ((Φ X).toReal + η)`:
1. for every `ξ ∈ VariationalAnalysis.limitingSubdiff Φ X'`,
   `1 ≤ ‖ξ‖ * deriv φ ((Φ X').toReal - (Φ X).toReal)`, and
2. if `(VariationalAnalysis.limitingSubdiff Φ X').Nonempty`,
   `1 ≤ Metric.infDist 0 (VariationalAnalysis.limitingSubdiff Φ X') *
     deriv φ ((Φ X').toReal - (Φ X).toReal)`. -/
theorem exists_concave_power_kl_of_isMatrixSemialgebraicEReal {n r : ℕ}
    {Φ : Matrix (Fin n) (Fin r) ℝ → EReal} (hΦ : IsMatrixSemialgebraicEReal Φ)
    {X : Matrix (Fin n) (Fin r) ℝ} (hdom : Φ X ≠ ⊤) :
    ∃ σ ∈ Set.Ico (0 : ℝ) 1, ∃ c > (0 : ℝ), ∃ η > (0 : ℝ), ∃ Υ ∈ 𝓝 X,
      let φ : ℝ → ℝ := fun t ↦ c * t ^ (1 - σ)
      ContinuousOn φ (Set.Ico 0 η) ∧
      ConcaveOn ℝ (Set.Ico 0 η) φ ∧
      TauCeti.IsDesingularizingOn η φ ∧
      ∀ X' ∈ Υ, Φ X' ≠ ⊥ → Φ X' ≠ ⊤ →
        (Φ X).toReal < (Φ X').toReal → (Φ X').toReal < (Φ X).toReal + η →
          (∀ ξ ∈ VariationalAnalysis.limitingSubdiff Φ X',
            1 ≤ ‖ξ‖ * deriv φ ((Φ X').toReal - (Φ X).toReal)) ∧
          ((VariationalAnalysis.limitingSubdiff Φ X').Nonempty →
            1 ≤ Metric.infDist 0 (VariationalAnalysis.limitingSubdiff Φ X') *
              deriv φ ((Φ X').toReal - (Φ X).toReal)) := by
  have hX_bot : Φ X ≠ ⊥ := by
    have hb := hΦ.1 ((matrixFlatCLE n r).symm X)
    rwa [Function.comp_apply, (matrixFlatCLE n r).apply_symm_apply] at hb
  have hX_coe : ((Φ X).toReal : EReal) = Φ X := EReal.coe_toReal hdom hX_bot
  obtain ⟨U, hU, η, c₀, σ, hc₀, hσ, hkl⟩ :=
    VariationalAnalysis.exists_lojasiewiczProfile_subdiffKL_of_isSemialgebraicEReal hΦ
      ((matrixFlatCLE n r).symm X)
  have hη : 0 < η := hkl.1.eta_pos
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ.2
  let M : ℝ := Real.sqrt (n * r) + 1
  have hM_pos : 0 < M := by positivity
  let c : ℝ := (M * c₀) / (1 - σ)
  have hc_pos : 0 < c := div_pos (mul_pos hM_pos hc₀) h1σ
  let φ : ℝ → ℝ := fun t ↦ c * t ^ (1 - σ)
  have hφ_eq_pos : ∀ t > (0 : ℝ), φ t = TauCeti.lojasiewiczProfile (M * c₀) σ t := fun t ht ↦ by
    rw [TauCeti.lojasiewiczProfile_of_pos ht]
  have hφ_eq_nonneg : Set.EqOn (TauCeti.lojasiewiczProfile (M * c₀) σ) φ (Set.Ici 0) :=
    fun t ht ↦ TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg hσ.2 ht
  have hdes_prof : TauCeti.IsDesingularizingOn η (TauCeti.lojasiewiczProfile (M * c₀) σ) :=
    TauCeti.isDesingularizingOn_lojasiewiczProfile hη (mul_pos hM_pos hc₀) hσ
  have hcont : ContinuousOn φ (Set.Ico 0 η) :=
    hdes_prof.continuousOn.congr (hφ_eq_nonneg.mono Set.Ico_subset_Ici_self).symm
  have hconc : ConcaveOn ℝ (Set.Ico 0 η) φ :=
    hdes_prof.concaveOn.congr (hφ_eq_nonneg.mono Set.Ico_subset_Ici_self)
  have hφ_deriv : ∀ t > (0 : ℝ),
      HasDerivAt φ ((M * c₀) * t ^ (-σ)) t := fun t ht ↦ by
    refine (TauCeti.hasDerivAt_lojasiewiczProfile (c := M * c₀) hσ.2 ht).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hφ_eq_pos s hs
  have hdes_φ : TauCeti.IsDesingularizingOn η φ :=
    ⟨hη, by simp [φ, Real.zero_rpow h1σ.ne'], hcont, hconc, fun t ht ↦
      ⟨(hφ_deriv t ht.1).differentiableAt,
        (hφ_deriv t ht.1).deriv.symm ▸ mul_pos (mul_pos hM_pos hc₀) (Real.rpow_pos_of_pos ht.1 _)⟩⟩
  have hΥ : (matrixFlatCLE n r).symm ⁻¹' U ∈ 𝓝 X :=
    ((matrixFlatCLE n r).symm.continuous.continuousAt (x := X)).preimage_mem_nhds hU
  refine ⟨σ, hσ, c, hc_pos, η, hη, (matrixFlatCLE n r).symm ⁻¹' U, hΥ, hcont, hconc, hdes_φ,
    fun X' hX' hbot htop hlt₁ hlt₂ ↦ ?_⟩
  have hstrict : Φ X < Φ X' := by
    rw [← hX_coe, ← EReal.coe_toReal htop hbot]
    exact EReal.coe_lt_coe_iff.mpr hlt₁
  have hlt₁' : (Φ X).toReal < (Φ X').toReal := by
    rw [← EReal.coe_lt_coe_iff, hX_coe, EReal.coe_toReal htop hbot]
    exact hstrict
  set Δ : ℝ := (Φ X').toReal - (Φ X).toReal
  have hΔ_pos : 0 < Δ := sub_pos.mpr hlt₁'
  have hderiv_eq : deriv φ Δ = M * deriv (TauCeti.lojasiewiczProfile c₀ σ) Δ := by
    rw [(hφ_deriv Δ hΔ_pos).deriv, TauCeti.deriv_lojasiewiczProfile hσ.2 hΔ_pos, mul_assoc]
  have hderiv_pos : 0 < deriv φ Δ := hdes_φ.deriv_pos ⟨hΔ_pos, by dsimp [Δ]; linarith⟩
  have hpure : ∀ ξ ∈ VariationalAnalysis.limitingSubdiff Φ X', 1 ≤ ‖ξ‖ * deriv φ Δ := by
    intro ξ hξ
    let ζ := ξ.comp (matrixFlatCLE n r : (Fin (n * r) → ℝ) →L[ℝ] Matrix (Fin n) (Fin r) ℝ)
    have hξ' : ξ ∈ VariationalAnalysis.limitingSubdiff Φ
        ((matrixFlatCLE n r) ((matrixFlatCLE n r).symm X')) := by
      rwa [(matrixFlatCLE n r).apply_symm_apply]
    have hζ_mem : ζ ∈ VariationalAnalysis.limitingSubdiff (Φ ∘ matrixFlatCLE n r)
        ((matrixFlatCLE n r).symm X') :=
      (VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv (matrixFlatCLE n r)).mpr
        hξ'
    have hval : ((Φ ∘ matrixFlatCLE n r) ((matrixFlatCLE n r).symm X')).toReal ∈
        Set.Ioo ((Φ ∘ matrixFlatCLE n r) ((matrixFlatCLE n r).symm X)).toReal
          (((Φ ∘ matrixFlatCLE n r) ((matrixFlatCLE n r).symm X)).toReal + η) := by
      rw [Function.comp_apply, Function.comp_apply,
        (matrixFlatCLE n r).apply_symm_apply, (matrixFlatCLE n r).apply_symm_apply]
      exact ⟨hlt₁', hlt₂⟩
    have hbot' : (Φ ∘ matrixFlatCLE n r) ((matrixFlatCLE n r).symm X') ≠ ⊥ := by
      rw [Function.comp_apply, (matrixFlatCLE n r).apply_symm_apply]; exact hbot
    have htop' : (Φ ∘ matrixFlatCLE n r) ((matrixFlatCLE n r).symm X') ≠ ⊤ := by
      rw [Function.comp_apply, (matrixFlatCLE n r).apply_symm_apply]; exact htop
    have h1 := hkl.2 ((matrixFlatCLE n r).symm X') hX' hbot' htop' hval ζ hζ_mem
    rw [Function.comp_apply, Function.comp_apply,
      (matrixFlatCLE n r).apply_symm_apply, (matrixFlatCLE n r).apply_symm_apply] at h1
    have hζ_le : ‖ζ‖ ≤ ‖ξ‖ * M := by
      refine ContinuousLinearMap.opNorm_le_bound ζ (mul_nonneg (norm_nonneg ξ) hM_pos.le)
        fun v ↦ ?_
      change ‖ξ (matrixFlatCLE n r v)‖ ≤ (‖ξ‖ * M) * ‖v‖
      calc ‖ξ (matrixFlatCLE n r v)‖
          ≤ ‖ξ‖ * ‖matrixFlatCLE n r v‖ := ξ.le_opNorm _
        _ ≤ ‖ξ‖ * (Real.sqrt (n * r) * ‖v‖) :=
            mul_le_mul_of_nonneg_left (norm_matrixFlatCLE_le v) (norm_nonneg ξ)
        _ ≤ (‖ξ‖ * M) * ‖v‖ := by
            have hleM : Real.sqrt (n * r) ≤ M := by dsimp [M]; linarith
            nlinarith [norm_nonneg ξ, norm_nonneg v]
    have hd₀_nn : 0 ≤ deriv (TauCeti.lojasiewiczProfile c₀ σ) Δ := by
      rw [TauCeti.deriv_lojasiewiczProfile hσ.2 hΔ_pos]
      exact mul_nonneg hc₀.le (Real.rpow_pos_of_pos hΔ_pos _).le
    calc (1 : ℝ) ≤ deriv (TauCeti.lojasiewiczProfile c₀ σ) Δ * ‖ζ‖ := h1
      _ ≤ deriv (TauCeti.lojasiewiczProfile c₀ σ) Δ * (‖ξ‖ * M) :=
          mul_le_mul_of_nonneg_left hζ_le hd₀_nn
      _ = ‖ξ‖ * (M * deriv (TauCeti.lojasiewiczProfile c₀ σ) Δ) := by ring
      _ = ‖ξ‖ * deriv φ Δ := by rw [← hderiv_eq]
  refine ⟨hpure, fun hne ↦ ?_⟩
  have hlb_dist : (deriv φ Δ)⁻¹ ≤ Metric.infDist 0 (VariationalAnalysis.limitingSubdiff Φ X') := by
    rw [Metric.le_infDist hne]
    intro ξ hξ
    rw [dist_zero_left, inv_le_iff_one_le_mul₀' hderiv_pos]
    simpa only [mul_comm] using hpure ξ hξ
  calc (1 : ℝ) = (deriv φ Δ)⁻¹ * deriv φ Δ := (inv_mul_cancel₀ hderiv_pos.ne').symm
    _ ≤ Metric.infDist 0 (VariationalAnalysis.limitingSubdiff Φ X') * deriv φ Δ :=
        mul_le_mul_of_nonneg_right hlb_dist hderiv_pos.le

end MatrixSemialgebraicKL

/-! ### 5. Concrete Non-Vacuity Witness on `Matrix (Fin 3) (Fin 2) ℝ` -/

section NonVacuity

attribute [local instance] Matrix.frobeniusNormedSpace

/-- Concrete non-vacuity witness on `Matrix (Fin 3) (Fin 2) ℝ`:
1. `(allKBlocks 3 2).card = 3`;
2. the composite Stiefel $\ell_1$-regularized quadratic objective on `Matrix (Fin 3) (Fin 2) ℝ` is
   `IsMatrixSemialgebraicEReal`, satisfies `IsSubdiffKLFun`, and takes a finite value at the
   canonical Stiefel embedding `X₀ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2)`;
3. `Matrix.stiefelTangentProj X₀` uniquely solves the tangent-space Frobenius projection problem. -/
theorem nonvacuity_principalBlocks_fin3_fin2 :
    (allKBlocks 3 2).card = 3 ∧
      ∃ (X₀ G₀ : Matrix (Fin 3) (Fin 2) ℝ) (Φ : Matrix (Fin 3) (Fin 2) ℝ → EReal),
        X₀ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) ∧
        G₀ ≠ 0 ∧
        Φ X₀ ≠ ⊥ ∧ Φ X₀ ≠ ⊤ ∧
        IsMatrixSemialgebraicEReal Φ ∧
        VariationalAnalysis.IsSubdiffKLFun Φ ∧
        ∃! Ybar : Matrix (Fin 3) (Fin 2) ℝ,
          Ybar ∈ Matrix.stiefelTangentSubspace X₀ ∧
            IsMinOn (fun Y : Matrix (Fin 3) (Fin 2) ℝ ↦ (1 / 2 : ℝ) * ‖Y - G₀‖ ^ 2)
              (Matrix.stiefelTangentSubspace X₀ : Set (Matrix (Fin 3) (Fin 2) ℝ)) Ybar ∧
            Ybar = G₀ - X₀ * ((1 / 2 : ℝ) • (X₀ᵀ * G₀ + G₀ᵀ * X₀)) := by
  refine ⟨by rw [card_allKBlocks]; decide, ?_⟩
  let B₀ : Fin 2 ↪ Fin 3 := ⟨Fin.castSucc, Fin.castSucc_injective 2⟩
  let X₀ : Matrix (Fin 3) (Fin 2) ℝ := blockIndMat B₀
  let G₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have hX₀ : X₀ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) := blockIndMat_mem_stiefelMatrixSet B₀
  have hG₀_ne : G₀ ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [G₀] at h00
  let Φ : Matrix (Fin 3) (Fin 2) ℝ → EReal := fun X ↦
    (((1 / 2 : ℝ) * weightedNormSq 1 X + ⟪G₀, X⟫_ℝ + 0 : ℝ) : EReal) +
      ((1 * ∑ i : Fin 3, ∑ j : Fin 2, |X i j| : ℝ) : EReal) +
      VariationalAnalysis.charIndicator (Matrix.stiefelMatrixSet (Fin 3) (Fin 2)) X
  have hΦ_semi : IsMatrixSemialgebraicEReal Φ :=
    isMatrixSemialgebraicEReal_add
      (isMatrixSemialgebraicEReal_add
        (isMatrixSemialgebraicEReal_quadratic 1 G₀ 0)
        (isMatrixSemialgebraicEReal_entryL1 1))
      (isMatrixSemialgebraicEReal_charIndicator_stiefelMatrixSet 3 2)
  have hΦ_val : Φ X₀ =
      ((((1 / 2 : ℝ) * weightedNormSq 1 X₀ + ⟪G₀, X₀⟫_ℝ + 0) +
        (1 * ∑ i : Fin 3, ∑ j : Fin 2, |X₀ i j|) : ℝ) : EReal) := by
    simp only [Φ, VariationalAnalysis.charIndicator_of_mem hX₀, add_zero, EReal.coe_add]
  refine ⟨X₀, G₀, Φ, hX₀, hG₀_ne, by rw [hΦ_val]; exact EReal.coe_ne_bot _,
    by rw [hΦ_val]; exact EReal.coe_ne_top _, hΦ_semi,
    isSubdiffKLFun_of_isMatrixSemialgebraicEReal hΦ_semi,
    existsUnique_isMinOn_stiefelTangentSubspace hX₀ G₀⟩

end NonVacuity

end Papers.arxiv_2304_03641
