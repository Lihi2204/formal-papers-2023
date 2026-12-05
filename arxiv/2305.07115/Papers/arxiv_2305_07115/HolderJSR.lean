module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rabia Hameed, Sidra Nosheen, "Relationship
   between the 2n-points binary and (3n-1)-points quaternary approximating subdivision schemes",
   arXiv:2305.07115 (v1), https://arxiv.org/abs/2305.07115. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07115.HolderBasics
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Structural Joint Spectral Radius Lemmas

This module proves general structural properties of the matrix joint spectral radius used in the
binary-to-quaternary subdivision regularity reduction: invariance under index reindexing, the
pairwise-product squaring identity, block lower-triangular reduction (on both sum types and
`Fin (m + n)`), and vanishing on strictly lower-triangular families. All results are proved under
standard Lean axioms.

## Main declarations

* `jointSpectralRadius_reindex`: reindexing rows and columns preserves the joint spectral radius.
* `jointSpectralRadius_prod_set_eq_sq`: the joint spectral radius of pairwise products `{A * B}`
  equals the square of the joint spectral radius.
* `blockTopLeft`, `blockBotRight`: principal diagonal blocks of `(m + n) × (m + n)` matrices.
* `jointSpectralRadius_blockLowerTriangular_sum`, `jointSpectralRadius_blockLowerTriangular`:
  the joint spectral radius of a bounded block lower-triangular family equals the maximum of the
  joint spectral radii of its two diagonal block families.
* `jointSpectralRadius_strictlyLowerTriangular_eq_zero`: bounded strictly lower-triangular matrix
  families have joint spectral radius `0`.

## Source correspondence

Supports the general binary-to-quaternary regularity reduction underlying Section 4 of
Rabia Hameed and Sidra Nosheen, *Relationship Between the $2n$-points Binary and
$(3n-1)$-points Quaternary Approximating Subdivision Schemes*, `arXiv:2305.07115v1`.
-/

public section

namespace Papers.arxiv_2305_07115

open Filter
open scoped Matrix NNReal Topology Matrix.Norms.Operator

private lemma linfty_opNorm_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (M : Matrix ι ι ℝ) :
    ‖Matrix.reindex e e M‖ = ‖M‖ := by
  refine le_antisymm
    (linfty_opNorm_le_of_rowSum_le (norm_nonneg M) fun i ↦ by
      rw [Fintype.sum_equiv e.symm _ (fun j : ι ↦ |M (e.symm i) j|) fun j ↦ by
        simp [Matrix.reindex_apply, Matrix.submatrix_apply]]
      exact rowSum_le_linfty_opNorm M (e.symm i))
    (linfty_opNorm_le_of_rowSum_le (norm_nonneg _) fun i ↦ by
      rw [Fintype.sum_equiv e _ (fun j : κ ↦ |(Matrix.reindex e e M) (e i) j|) fun j ↦ by
        simp [Matrix.reindex_apply, Matrix.submatrix_apply]]
      exact rowSum_le_linfty_opNorm (Matrix.reindex e e M) (e i))

private lemma list_ofFn_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) {k : ℕ} (f : Fin k → Matrix ι ι ℝ) :
    (List.ofFn fun r : Fin k ↦ Matrix.reindex e e (f r)).prod =
      Matrix.reindex e e (List.ofFn f).prod := by
  induction k with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil]
    ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, ih]
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e.symm _ _ fun l ↦ by simp

/-- Reindexing rows and columns by a bijection preserves the joint spectral radius. -/
theorem jointSpectralRadius_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (S : Set (Matrix ι ι ℝ)) :
    Matrix.jointSpectralRadius (Matrix.reindex e e '' S) = Matrix.jointSpectralRadius S := by
  have hbdd : Bornology.IsBounded (Matrix.reindex e e '' S) ↔ Bornology.IsBounded S := by
    rw [Matrix.isBounded_iff_bddAbove_linfty_opNorm, Matrix.isBounded_iff_bddAbove_linfty_opNorm]
    constructor
    · rintro ⟨C, hC⟩
      refine ⟨C, ?_⟩
      rintro _ ⟨M, hM, rfl⟩
      dsimp only
      rw [← linfty_opNorm_reindex e M]
      exact hC ⟨Matrix.reindex e e M, ⟨M, hM, rfl⟩, rfl⟩
    · rintro ⟨C, hC⟩
      refine ⟨C, ?_⟩
      rintro _ ⟨_, ⟨M, hM, rfl⟩, rfl⟩
      dsimp only
      rw [linfty_opNorm_reindex e M]
      exact hC ⟨M, hM, rfl⟩
  have hsup (k : ℕ) :
      Matrix.jointProductOpNormSup (Matrix.reindex e e '' S) k =
        Matrix.jointProductOpNormSup S k := by
    rw [Matrix.jointProductOpNormSup_def, Matrix.jointProductOpNormSup_def]
    congr 1; ext x; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hκ, hne, hSb, f, hf, rfl⟩
      obtain ⟨_, M₀, hM₀, _⟩ := hne
      choose g hg hgf using fun r ↦ hf r
      have hf_eq : f = fun r ↦ Matrix.reindex e e (g r) := funext fun r ↦ (hgf r).symm
      refine ⟨⟨e.symm hκ.some⟩, ⟨M₀, hM₀⟩, hbdd.mp hSb, g, hg, ?_⟩
      rw [hf_eq, list_ofFn_reindex, linfty_opNorm_reindex]
    · rintro ⟨hι, hSne, hSb, g, hg, rfl⟩
      refine ⟨⟨e hι.some⟩, hSne.image _, hbdd.mpr hSb, fun r ↦ Matrix.reindex e e (g r),
        fun r ↦ ⟨g r, hg r, rfl⟩, ?_⟩
      rw [list_ofFn_reindex, linfty_opNorm_reindex]
  rw [Matrix.jointSpectralRadius_def, Matrix.jointSpectralRadius_def]
  simp_rw [hsup]

private lemma list_ofFn_double {α : Type*} [Monoid α] :
    ∀ {k : ℕ} (f : Fin (2 * k) → α),
      (List.ofFn f).prod =
        (List.ofFn fun r : Fin k ↦ f ⟨2 * r.1, by omega⟩ * f ⟨2 * r.1 + 1, by omega⟩).prod
  | 0, _ => by simp
  | k + 1, f => by
    have h1 : (List.ofFn f).prod =
        f 0 * f (Fin.succ 0) * (List.ofFn fun i : Fin (2 * k) ↦ f i.succ.succ).prod := by
      rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, ← mul_assoc]; rfl
    have h2 := list_ofFn_double (fun i : Fin (2 * k) ↦ f i.succ.succ)
    rw [h1, h2, List.ofFn_succ, List.prod_cons]
    refine congrArg₂ (· * ·) rfl (congrArg List.prod (congrArg List.ofFn (funext fun r ↦ ?_)))
    have h0 : (⟨2 * r.1, by omega⟩ : Fin (2 * k)).succ.succ =
        ⟨2 * r.succ.1, by omega⟩ := by ext; simp; omega
    have h1' : (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * k)).succ.succ =
        ⟨2 * r.succ.1 + 1, by omega⟩ := by ext; simp; omega
    rw [h0, h1']

/-- The joint spectral radius of the pairwise-product set `{A * B | A ∈ S, B ∈ S}` equals the
square of the joint spectral radius of `S`. -/
theorem jointSpectralRadius_prod_set_eq_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Set (Matrix ι ι ℝ)} (hS : Bornology.IsBounded S) :
    Matrix.jointSpectralRadius {M : Matrix ι ι ℝ | ∃ A ∈ S, ∃ B ∈ S, M = A * B} =
      (Matrix.jointSpectralRadius S) ^ 2 := by
  let S2 : Set (Matrix ι ι ℝ) := {M : Matrix ι ι ℝ | ∃ A ∈ S, ∃ B ∈ S, M = A * B}
  have hS2 : Bornology.IsBounded S2 := by
    obtain ⟨C, hC⟩ := (Matrix.isBounded_iff_bddAbove_linfty_opNorm S).mp hS
    rw [Matrix.isBounded_iff_bddAbove_linfty_opNorm]
    refine ⟨(max C 0) ^ 2, ?_⟩
    rintro _ ⟨_, ⟨A, hA, B, hB, rfl⟩, rfl⟩
    dsimp only
    rw [sq]
    exact (Matrix.linfty_opNorm_mul A B).trans (mul_le_mul
      ((hC ⟨A, hA, rfl⟩).trans (le_max_left C 0))
      ((hC ⟨B, hB, rfl⟩).trans (le_max_left C 0)) (norm_nonneg B) (le_max_right C 0))
  have hne_iff : S2.Nonempty ↔ S.Nonempty :=
    ⟨fun ⟨_, A, hA, _, _, _⟩ ↦ ⟨A, hA⟩, fun ⟨A, hA⟩ ↦ ⟨A * A, A, hA, A, hA, rfl⟩⟩
  have hsup (k : ℕ) :
      Matrix.jointProductOpNormSup S2 k = Matrix.jointProductOpNormSup S (2 * k) := by
    rw [Matrix.jointProductOpNormSup_def, Matrix.jointProductOpNormSup_def]
    congr 1; ext x; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hι, hS2ne, _, f, hf, rfl⟩
      choose a ha b hb hfab using fun r ↦ hf r
      let g : Fin (2 * k) → Matrix ι ι ℝ := fun r ↦
        if r.1 % 2 = 0 then a ⟨r.1 / 2, by omega⟩ else b ⟨r.1 / 2, by omega⟩
      refine ⟨hι, hne_iff.mp hS2ne, hS, g, fun r ↦ by dsimp only [g]; split_ifs <;> tauto, ?_⟩
      congr 1
      rw [list_ofFn_double g]
      congr 1
      refine congrArg List.ofFn (funext fun r ↦ ?_)
      simp only [g]
      split_ifs <;> first | omega | (rw [hfab r]; congr 1 <;> (congr 1; ext; dsimp only; omega))
    · rintro ⟨hι, hSne, _, g, hg, rfl⟩
      let f : Fin k → Matrix ι ι ℝ := fun r ↦
        g ⟨2 * r.1, by omega⟩ * g ⟨2 * r.1 + 1, by omega⟩
      refine ⟨hι, hne_iff.mpr hSne, hS2, f, fun r ↦ ⟨_, hg _, _, hg _, rfl⟩, ?_⟩
      rw [list_ofFn_double g]
  have hsub : Tendsto (fun k : ℕ ↦ Matrix.jointProductOpNormSup S (2 * k) ^ ((2 * k : ℕ) : ℝ)⁻¹)
      atTop (𝓝 (Matrix.jointSpectralRadius S)) :=
    (Matrix.tendsto_jointSpectralRadius_opNorm S).comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have h2 : Tendsto (fun k : ℕ ↦ Matrix.jointProductOpNormSup S2 k ^ (k : ℝ)⁻¹)
      atTop (𝓝 ((Matrix.jointSpectralRadius S) ^ 2)) := by
    refine (hsub.pow 2).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    rw [hsup k, ← Real.rpow_natCast,
      ← Real.rpow_mul (Matrix.jointProductOpNormSup_nonneg S (2 * k))]
    congr 1
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hk0]
  exact tendsto_nhds_unique (Matrix.tendsto_jointSpectralRadius_opNorm S2) h2

private lemma linfty_opNorm_toBlocks₁₁_le {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix (α ⊕ β) (α ⊕ β) ℝ) : ‖M.toBlocks₁₁‖ ≤ ‖M‖ :=
  linfty_opNorm_le_of_rowSum_le (norm_nonneg M) fun i ↦ by
    have hs := Fintype.sum_sum_type (fun j : α ⊕ β ↦ |M (Sum.inl i) j|)
    have hnn : 0 ≤ ∑ j : β, |M (Sum.inl i) (Sum.inr j)| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hrow := rowSum_le_linfty_opNorm M (Sum.inl i)
    change ∑ j : α, |M (Sum.inl i) (Sum.inl j)| ≤ ‖M‖
    linarith

private lemma linfty_opNorm_toBlocks₂₁_le {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix (α ⊕ β) (α ⊕ β) ℝ) : ‖M.toBlocks₂₁‖ ≤ ‖M‖ :=
  linfty_opNorm_le_of_rowSum_le (norm_nonneg M) fun i ↦ by
    have hs := Fintype.sum_sum_type (fun j : α ⊕ β ↦ |M (Sum.inr i) j|)
    have hnn : 0 ≤ ∑ j : β, |M (Sum.inr i) (Sum.inr j)| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hrow := rowSum_le_linfty_opNorm M (Sum.inr i)
    change ∑ j : α, |M (Sum.inr i) (Sum.inl j)| ≤ ‖M‖
    linarith

private lemma linfty_opNorm_toBlocks₂₂_le {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix (α ⊕ β) (α ⊕ β) ℝ) : ‖M.toBlocks₂₂‖ ≤ ‖M‖ :=
  linfty_opNorm_le_of_rowSum_le (norm_nonneg M) fun i ↦ by
    have hs := Fintype.sum_sum_type (fun j : α ⊕ β ↦ |M (Sum.inr i) j|)
    have hnn : 0 ≤ ∑ j : α, |M (Sum.inr i) (Sum.inl j)| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hrow := rowSum_le_linfty_opNorm M (Sum.inr i)
    change ∑ j : β, |M (Sum.inr i) (Sum.inr j)| ≤ ‖M‖
    linarith

private lemma linfty_opNorm_le_blocks_of_toBlocks₁₂_eq_zero {α β : Type*} [Fintype α] [Fintype β]
    {M : Matrix (α ⊕ β) (α ⊕ β) ℝ} (h12 : M.toBlocks₁₂ = 0) :
    ‖M‖ ≤ ‖M.toBlocks₁₁‖ + ‖M.toBlocks₂₁‖ + ‖M.toBlocks₂₂‖ := by
  refine linfty_opNorm_le_of_rowSum_le (by positivity) fun i ↦ ?_
  cases i with
  | inl i =>
    rw [Fintype.sum_sum_type]
    have hz : ∑ j : β, |M (Sum.inl i) (Sum.inr j)| = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hij : M (Sum.inl i) (Sum.inr j) = 0 := congr_fun (congr_fun h12 i) j
        simp [hij]
    have h1 : ∑ j : α, |M (Sum.inl i) (Sum.inl j)| ≤ ‖M.toBlocks₁₁‖ :=
      rowSum_le_linfty_opNorm M.toBlocks₁₁ i
    linarith [norm_nonneg M.toBlocks₂₁, norm_nonneg M.toBlocks₂₂]
  | inr i =>
    rw [Fintype.sum_sum_type]
    have h2 : ∑ j : α, |M (Sum.inr i) (Sum.inl j)| ≤ ‖M.toBlocks₂₁‖ :=
      rowSum_le_linfty_opNorm M.toBlocks₂₁ i
    have h3 : ∑ j : β, |M (Sum.inr i) (Sum.inr j)| ≤ ‖M.toBlocks₂₂‖ :=
      rowSum_le_linfty_opNorm M.toBlocks₂₂ i
    linarith [norm_nonneg M.toBlocks₁₁]

private lemma list_prod_blocks_of_toBlocks₁₂_eq_zero {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] :
    ∀ (L : List (Matrix (α ⊕ β) (α ⊕ β) ℝ)), (∀ M ∈ L, M.toBlocks₁₂ = 0) →
      L.prod.toBlocks₁₂ = 0 ∧
      L.prod.toBlocks₁₁ = (L.map Matrix.toBlocks₁₁).prod ∧
      L.prod.toBlocks₂₂ = (L.map Matrix.toBlocks₂₂).prod ∧
      L.prod.toBlocks₂₁ =
        ∑ r : Fin L.length,
          ((L.take r.1).map Matrix.toBlocks₂₂).prod * (L[r.1]).toBlocks₂₁ *
            ((L.drop (r.1 + 1)).map Matrix.toBlocks₁₁).prod
  | [], _ => by
    simp only [List.prod_nil, List.map_nil, List.length_nil, Finset.univ_eq_empty,
      Finset.sum_empty]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;>
      simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
        Matrix.one_apply]
  | M :: L, hL => by
    have hM : M.toBlocks₁₂ = 0 := hL M (by simp)
    obtain ⟨h12, h11, h22, h21⟩ :=
      list_prod_blocks_of_toBlocks₁₂_eq_zero L fun N hN ↦ hL N (by simp [hN])
    have hmul : M * L.prod = Matrix.fromBlocks
        (M.toBlocks₁₁ * L.prod.toBlocks₁₁) 0
        (M.toBlocks₂₁ * L.prod.toBlocks₁₁ + M.toBlocks₂₂ * L.prod.toBlocks₂₁)
        (M.toBlocks₂₂ * L.prod.toBlocks₂₂) := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks M, ← Matrix.fromBlocks_toBlocks L.prod,
        hM, h12]
      rw [Matrix.fromBlocks_multiply]; simp
    rw [List.prod_cons, hmul]
    simp only [Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₁₁,
      Matrix.toBlocks_fromBlocks₂₂, Matrix.toBlocks_fromBlocks₂₁, h11, h22, h21,
      List.map_cons, List.prod_cons, List.length_cons, true_and]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.take_zero, List.map_nil, List.prod_nil, Matrix.one_mul,
      List.getElem_cons_zero, Nat.zero_add, List.drop_succ_cons, List.drop_zero,
      Fin.val_succ, List.take_succ_cons, List.map_cons, List.prod_cons,
      List.getElem_cons_succ, Matrix.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ by simp only [Matrix.mul_assoc]

private lemma exists_mul_pow_bound_of_jsr_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Set (Matrix ι ι ℝ)} {ρ' : ℝ} (hρ : Matrix.jointSpectralRadius T < ρ') :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ j : ℕ, Matrix.jointProductOpNormSup T j ≤ K * ρ' ^ j := by
  have hρpos : 0 < ρ' := lt_of_le_of_lt (Matrix.jointSpectralRadius_nonneg T) hρ
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((Matrix.tendsto_jointSpectralRadius_opNorm T).eventually (gt_mem_nhds hρ))
  let N' := max N 1
  let s : Finset ℕ := Finset.range N'
  have hsne : s.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  let K : ℝ := max 1 (s.sup' hsne fun j ↦ Matrix.jointProductOpNormSup T j / ρ' ^ j)
  refine ⟨K, le_max_left _ _, fun j ↦ ?_⟩
  by_cases hj : N' ≤ j
  · have hnn := Matrix.jointProductOpNormSup_nonneg T j
    have hlt := (hN j (le_trans (le_max_left N 1) hj)).le
    have htail : Matrix.jointProductOpNormSup T j ≤ ρ' ^ j := by
      calc Matrix.jointProductOpNormSup T j
          = (Matrix.jointProductOpNormSup T j ^ (j : ℝ)⁻¹) ^ j :=
            (Real.rpow_inv_natCast_pow hnn (by omega)).symm
        _ ≤ ρ' ^ j := pow_le_pow_left₀ (Real.rpow_nonneg hnn _) hlt j
    exact htail.trans (le_mul_of_one_le_left (pow_nonneg hρpos.le j) (le_max_left _ _))
  · have hle : Matrix.jointProductOpNormSup T j / ρ' ^ j ≤ K :=
      (Finset.le_sup' (fun r ↦ Matrix.jointProductOpNormSup T r / ρ' ^ r)
        (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
    exact (div_le_iff₀ (pow_pos hρpos j)).mp hle

private lemma norm_list_prod_le_jointProductOpNormSup_all {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {T : Set (Matrix ι ι ℝ)} (hTne : T.Nonempty) (hT : Bornology.IsBounded T)
    (L : List (Matrix ι ι ℝ)) (hL : ∀ M ∈ L, M ∈ T) :
    ‖L.prod‖ ≤ Matrix.jointProductOpNormSup T L.length := by
  rcases Nat.eq_zero_or_pos L.length with h0 | hpos
  · have hnil : L = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil
    simp [Matrix.jointProductOpNormSup_zero hTne hT]
  · have hofFn : List.ofFn (fun i : Fin L.length ↦ L[i.1]) = L := List.ofFn_getElem
    conv_lhs => rw [← hofFn]
    exact Matrix.norm_list_prod_le_jointProductOpNormSup hT hpos fun r ↦
      hL L[r.1] (List.getElem_mem r.2)

private lemma jsr_image_le_of_block_proj {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι]
    {S : Set (Matrix κ κ ℝ)} (hSne : S.Nonempty) (hS : Bornology.IsBounded S)
    (π : Matrix κ κ ℝ → Matrix ι ι ℝ)
    (hnorm : ∀ M, ‖π M‖ ≤ ‖M‖)
    (hprod : ∀ {k : ℕ} (g : Fin k → Matrix κ κ ℝ), (∀ r, g r ∈ S) →
      (List.ofFn fun r ↦ π (g r)).prod = π (List.ofFn g).prod) :
    Matrix.jointSpectralRadius (π '' S) ≤ Matrix.jointSpectralRadius S := by
  have hTne : (π '' S).Nonempty := hSne.image π
  have hT : Bornology.IsBounded (π '' S) := by
    obtain ⟨C, hC⟩ := (Matrix.isBounded_iff_bddAbove_linfty_opNorm S).mp hS
    rw [Matrix.isBounded_iff_bddAbove_linfty_opNorm]
    refine ⟨C, ?_⟩
    rintro _ ⟨_, ⟨M, hM, rfl⟩, rfl⟩
    dsimp only
    exact (hnorm M).trans (hC ⟨M, hM, rfl⟩)
  refine le_of_tendsto_of_tendsto (Matrix.tendsto_jointSpectralRadius_opNorm (π '' S))
    (Matrix.tendsto_jointSpectralRadius_opNorm S) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  refine Real.rpow_le_rpow (Matrix.jointProductOpNormSup_nonneg _ k) ?_ (by positivity)
  rw [Matrix.jointProductOpNormSup_def]
  obtain ⟨A₀, hA₀⟩ := hTne
  refine csSup_le ⟨‖(List.ofFn fun _ : Fin k ↦ A₀).prod‖,
    ‹Nonempty ι›, ⟨A₀, hA₀⟩, hT, fun _ ↦ A₀, fun _ ↦ hA₀, rfl⟩ ?_
  rintro _ ⟨_, _, _, f, hf, rfl⟩
  choose g hg hgf using fun r ↦ hf r
  have hf_eq : f = fun r ↦ π (g r) := funext fun r ↦ (hgf r).symm
  rw [hf_eq, hprod g hg]
  exact (hnorm _).trans (Matrix.norm_list_prod_le_jointProductOpNormSup hS (by omega) hg)

/-- For a bounded set of block lower-triangular matrices on `α ⊕ β` (top-right block `0`), the
joint spectral radius equals the maximum of the joint spectral radii of the two diagonal block
families. -/
theorem jointSpectralRadius_blockLowerTriangular_sum {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {S : Set (Matrix (α ⊕ β) (α ⊕ β) ℝ)}
    (hS : Bornology.IsBounded S) (h0 : ∀ M ∈ S, M.toBlocks₁₂ = 0) :
    Matrix.jointSpectralRadius S =
      max (Matrix.jointSpectralRadius (Matrix.toBlocks₁₁ '' S))
        (Matrix.jointSpectralRadius (Matrix.toBlocks₂₂ '' S)) := by
  let SA : Set (Matrix α α ℝ) := Matrix.toBlocks₁₁ '' S
  let SD : Set (Matrix β β ℝ) := Matrix.toBlocks₂₂ '' S
  have hSA : Bornology.IsBounded SA := by
    obtain ⟨C, hC⟩ := (Matrix.isBounded_iff_bddAbove_linfty_opNorm S).mp hS
    rw [Matrix.isBounded_iff_bddAbove_linfty_opNorm]
    refine ⟨C, ?_⟩
    rintro _ ⟨_, ⟨M, hM, rfl⟩, rfl⟩
    dsimp only
    exact (linfty_opNorm_toBlocks₁₁_le M).trans (hC ⟨M, hM, rfl⟩)
  have hSD : Bornology.IsBounded SD := by
    obtain ⟨C, hC⟩ := (Matrix.isBounded_iff_bddAbove_linfty_opNorm S).mp hS
    rw [Matrix.isBounded_iff_bddAbove_linfty_opNorm]
    refine ⟨C, ?_⟩
    rintro _ ⟨_, ⟨M, hM, rfl⟩, rfl⟩
    dsimp only
    exact (linfty_opNorm_toBlocks₂₂_le M).trans (hC ⟨M, hM, rfl⟩)
  by_cases hSne : S.Nonempty
  · by_cases hα : Nonempty α
    · by_cases hβ : Nonempty β
      · have hαβ : Nonempty (α ⊕ β) := ⟨Sum.inl hα.some⟩
        have hSAne : SA.Nonempty := hSne.image _
        have hSDne : SD.Nonempty := hSne.image _
        refine le_antisymm ?_ (max_le
          (jsr_image_le_of_block_proj hSne hS Matrix.toBlocks₁₁ linfty_opNorm_toBlocks₁₁_le
            fun g hg ↦ by
              obtain ⟨_, h11, _, _⟩ := list_prod_blocks_of_toBlocks₁₂_eq_zero (List.ofFn g)
                fun M hM ↦ by obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hM; exact h0 _ (hg r)
              rw [h11, List.map_ofFn]; rfl)
          (jsr_image_le_of_block_proj hSne hS Matrix.toBlocks₂₂ linfty_opNorm_toBlocks₂₂_le
            fun g hg ↦ by
              obtain ⟨_, _, h22, _⟩ := list_prod_blocks_of_toBlocks₁₂_eq_zero (List.ofFn g)
                fun M hM ↦ by obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hM; exact h0 _ (hg r)
              rw [h22, List.map_ofFn]; rfl))
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        set ρ' : ℝ := max (Matrix.jointSpectralRadius SA) (Matrix.jointSpectralRadius SD) + ε
        have hρA : Matrix.jointSpectralRadius SA < ρ' := by
          linarith [le_max_left (Matrix.jointSpectralRadius SA) (Matrix.jointSpectralRadius SD)]
        have hρD : Matrix.jointSpectralRadius SD < ρ' := by
          linarith [le_max_right (Matrix.jointSpectralRadius SA) (Matrix.jointSpectralRadius SD)]
        have hρpos : 0 < ρ' := lt_of_le_of_lt (Matrix.jointSpectralRadius_nonneg SA) hρA
        obtain ⟨K₁, hK₁, hbdA⟩ := exists_mul_pow_bound_of_jsr_lt hρA
        obtain ⟨K₂, hK₂, hbdD⟩ := exists_mul_pow_bound_of_jsr_lt hρD
        let K : ℝ := max K₁ K₂
        have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_trans hK₁ (le_max_left _ _))
        obtain ⟨C₀, hC₀⟩ := (Matrix.isBounded_iff_bddAbove_linfty_opNorm S).mp hS
        let C : ℝ := max C₀ 0
        have hCnn : 0 ≤ C := le_max_right _ _
        have hC21 (M : Matrix (α ⊕ β) (α ⊕ β) ℝ) (hM : M ∈ S) : ‖M.toBlocks₂₁‖ ≤ C :=
          (linfty_opNorm_toBlocks₂₁_le M).trans ((hC₀ ⟨M, hM, rfl⟩).trans (le_max_left _ _))
        let M₀ : ℝ := max (2 * K) (K ^ 2 * C / ρ') + 1
        have hM₀pos : 0 < M₀ := by
          have : 0 ≤ max (2 * K) (K ^ 2 * C / ρ') := le_trans (by positivity) (le_max_left _ _)
          linarith
        have hword (k : ℕ) (hk : 0 < k) :
            Matrix.jointProductOpNormSup S k ≤ ((k : ℝ) + 1) * M₀ * ρ' ^ k := by
          rw [Matrix.jointProductOpNormSup_def]
          obtain ⟨A₀, hA₀⟩ := hSne
          refine csSup_le ⟨‖(List.ofFn fun _ : Fin k ↦ A₀).prod‖,
            hαβ, ⟨A₀, hA₀⟩, hS, fun _ ↦ A₀, fun _ ↦ hA₀, rfl⟩ ?_
          rintro _ ⟨_, _, _, f, hf, rfl⟩
          let L := List.ofFn f
          have hLlen : L.length = k := List.length_ofFn
          have hLin : ∀ M ∈ L, M ∈ S := fun M hM ↦ by
            obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hM; exact hf r
          obtain ⟨h12, h11, h22, h21⟩ :=
            list_prod_blocks_of_toBlocks₁₂_eq_zero L fun M hM ↦ h0 M (hLin M hM)
          have hboundA (L' : List (Matrix (α ⊕ β) (α ⊕ β) ℝ)) (hL' : ∀ M ∈ L', M ∈ S) :
              ‖(L'.map Matrix.toBlocks₁₁).prod‖ ≤ K * ρ' ^ L'.length := by
            have h1 := norm_list_prod_le_jointProductOpNormSup_all hSAne hSA
              (L'.map Matrix.toBlocks₁₁) fun N hN ↦ by
                obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hN; exact ⟨M, hL' M hM, rfl⟩
            rw [List.length_map] at h1
            exact h1.trans ((hbdA L'.length).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hρpos.le _)))
          have hboundD (L' : List (Matrix (α ⊕ β) (α ⊕ β) ℝ)) (hL' : ∀ M ∈ L', M ∈ S) :
              ‖(L'.map Matrix.toBlocks₂₂).prod‖ ≤ K * ρ' ^ L'.length := by
            have h1 := norm_list_prod_le_jointProductOpNormSup_all hSDne hSD
              (L'.map Matrix.toBlocks₂₂) fun N hN ↦ by
                obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hN; exact ⟨M, hL' M hM, rfl⟩
            rw [List.length_map] at h1
            exact h1.trans ((hbdD L'.length).trans
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρpos.le _)))
          have hnorm11 : ‖L.prod.toBlocks₁₁‖ ≤ K * ρ' ^ k := by
            rw [h11, ← hLlen]; exact hboundA L hLin
          have hnorm22 : ‖L.prod.toBlocks₂₂‖ ≤ K * ρ' ^ k := by
            rw [h22, ← hLlen]; exact hboundD L hLin
          have hnorm21 : ‖L.prod.toBlocks₂₁‖ ≤ (k : ℝ) * (K ^ 2 * C) * ρ' ^ (k - 1) := by
            rw [h21]
            refine (norm_sum_le _ _).trans ?_
            calc ∑ r : Fin L.length,
                    ‖((L.take r.1).map Matrix.toBlocks₂₂).prod * (L[r.1]).toBlocks₂₁ *
                      ((L.drop (r.1 + 1)).map Matrix.toBlocks₁₁).prod‖
                ≤ ∑ _r : Fin L.length, K ^ 2 * C * ρ' ^ (k - 1) := by
                  refine Finset.sum_le_sum fun r _ ↦ ?_
                  have hD := hboundD (L.take r.1) fun M hM ↦ hLin M (List.mem_of_mem_take hM)
                  have hA := hboundA (L.drop (r.1 + 1)) fun M hM ↦ hLin M (List.mem_of_mem_drop hM)
                  have hCmid := hC21 L[r.1] (hLin L[r.1] (List.getElem_mem r.2))
                  have hlenD : (L.take r.1).length = r.1 := by simp [le_of_lt r.2]
                  have hlenA : (L.drop (r.1 + 1)).length = k - 1 - r.1 := by simp [hLlen]; omega
                  rw [hlenD] at hD; rw [hlenA] at hA
                  have hmul := (Matrix.linfty_opNorm_mul _ _).trans
                    (mul_le_mul ((Matrix.linfty_opNorm_mul _ _).trans
                      (mul_le_mul hD hCmid (norm_nonneg _) (by positivity))) hA
                      (norm_nonneg _) (by positivity))
                  have hpow : ρ' ^ r.1 * ρ' ^ (k - 1 - r.1) = ρ' ^ (k - 1) := by
                    rw [← pow_add]; congr 1; omega
                  calc _ ≤ (K * ρ' ^ r.1) * C * (K * ρ' ^ (k - 1 - r.1)) := hmul
                    _ = K ^ 2 * C * (ρ' ^ r.1 * ρ' ^ (k - 1 - r.1)) := by ring
                    _ = K ^ 2 * C * ρ' ^ (k - 1) := by rw [hpow]
              _ = (k : ℝ) * (K ^ 2 * C) * ρ' ^ (k - 1) := by
                  simp [Finset.sum_const, hLlen, nsmul_eq_mul, mul_assoc]
          have hpowk : ρ' ^ k = ρ' * ρ' ^ (k - 1) := by
            cases k with | zero => omega | succ m => simp [pow_succ']
          have h21' : ‖L.prod.toBlocks₂₁‖ ≤ (k : ℝ) * (K ^ 2 * C / ρ') * ρ' ^ k := by
            rw [hpowk]
            have hEq : (k : ℝ) * (K ^ 2 * C / ρ') * (ρ' * ρ' ^ (k - 1)) =
                (k : ℝ) * (K ^ 2 * C) * ρ' ^ (k - 1) := by field_simp [hρpos.ne']
            rw [hEq]; exact hnorm21
          have h1M : 2 * K ≤ M₀ := by linarith [le_max_left (2 * K) (K ^ 2 * C / ρ')]
          have h2M : K ^ 2 * C / ρ' ≤ M₀ := by linarith [le_max_right (2 * K) (K ^ 2 * C / ρ')]
          have hsum_le : 2 * K + (k : ℝ) * (K ^ 2 * C / ρ') ≤ ((k : ℝ) + 1) * M₀ := by
            nlinarith [Nat.cast_nonneg (α := ℝ) k]
          calc ‖L.prod‖
              ≤ ‖L.prod.toBlocks₁₁‖ + ‖L.prod.toBlocks₂₁‖ + ‖L.prod.toBlocks₂₂‖ :=
                linfty_opNorm_le_blocks_of_toBlocks₁₂_eq_zero h12
            _ ≤ (2 * K + (k : ℝ) * (K ^ 2 * C / ρ')) * ρ' ^ k := by linarith
            _ ≤ ((k : ℝ) + 1) * M₀ * ρ' ^ k :=
                mul_le_mul_of_nonneg_right hsum_le (pow_nonneg hρpos.le k)
        have ht1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (k : ℝ)⁻¹) atTop (𝓝 1) := by
          have hcomp := (tendsto_rpow_div_mul_add 1 1 (-1) zero_ne_one).comp
            (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
          refine hcomp.congr' ?_
          filter_upwards [eventually_ge_atTop (1 : ℕ)] with k _
          simp only [Function.comp_apply, one_mul, add_neg_cancel_right, one_div]
        have ht2 : Tendsto (fun k : ℕ ↦ M₀ ^ (k : ℝ)⁻¹) atTop (𝓝 1) := by
          have hinv : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
            tendsto_inv_atTop_nhds_zero_nat
          simpa [Function.comp_def, Real.rpow_zero] using
            (Real.continuousAt_const_rpow hM₀pos.ne').tendsto.comp hinv
        have htrhs : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (k : ℝ)⁻¹ * M₀ ^ (k : ℝ)⁻¹ * ρ')
            atTop (𝓝 ρ') := by simpa using (ht1.mul ht2).mul tendsto_const_nhds
        refine le_of_tendsto_of_tendsto (Matrix.tendsto_jointSpectralRadius_opNorm S) htrhs ?_
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
        calc Matrix.jointProductOpNormSup S k ^ (k : ℝ)⁻¹
            ≤ (((k : ℝ) + 1) * M₀ * ρ' ^ k) ^ (k : ℝ)⁻¹ :=
              Real.rpow_le_rpow (Matrix.jointProductOpNormSup_nonneg S k) (hword k (by omega))
                (by positivity)
          _ = ((k : ℝ) + 1) ^ (k : ℝ)⁻¹ * M₀ ^ (k : ℝ)⁻¹ * ρ' := by
              rw [Real.mul_rpow (by positivity) (pow_nonneg hρpos.le k),
                Real.mul_rpow (by positivity) hM₀pos.le,
                Real.pow_rpow_inv_natCast hρpos.le (by omega)]
      · have : IsEmpty β := not_nonempty_iff.mp hβ
        rw [Matrix.jointSpectralRadius_of_isEmpty SD,
          max_eq_left (Matrix.jointSpectralRadius_nonneg SA)]
        have hSA_eq : SA = Matrix.reindex (Equiv.sumEmpty α β) (Equiv.sumEmpty α β) '' S := by
          ext A; simp only [SA, Set.mem_image]
          refine exists_congr fun M ↦ and_congr_right fun _ ↦ ?_
          have : M.toBlocks₁₁ = Matrix.reindex (Equiv.sumEmpty α β) (Equiv.sumEmpty α β) M := by
            ext i j; simp [Matrix.toBlocks₁₁, Matrix.reindex_apply]
          rw [this]
        rw [hSA_eq, jointSpectralRadius_reindex]
    · have : IsEmpty α := not_nonempty_iff.mp hα
      rw [Matrix.jointSpectralRadius_of_isEmpty SA,
        max_eq_right (Matrix.jointSpectralRadius_nonneg SD)]
      have hSD_eq : SD = Matrix.reindex (Equiv.emptySum α β) (Equiv.emptySum α β) '' S := by
        ext A; simp only [SD, Set.mem_image]
        refine exists_congr fun M ↦ and_congr_right fun _ ↦ ?_
        have : M.toBlocks₂₂ = Matrix.reindex (Equiv.emptySum α β) (Equiv.emptySum α β) M := by
          ext i j; simp [Matrix.toBlocks₂₂, Matrix.reindex_apply]
        rw [this]
      rw [hSD_eq, jointSpectralRadius_reindex]
  · have hSemp : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hSne
    rw [hSemp]
    simp [Matrix.jointSpectralRadius_empty]

/-- The top-left `m × m` principal submatrix of an `(m + n) × (m + n)` matrix. -/
def blockTopLeft {m n : ℕ} {R : Type*} (M : Matrix (Fin (m + n)) (Fin (m + n)) R) :
    Matrix (Fin m) (Fin m) R :=
  M.submatrix (Fin.castAdd n) (Fin.castAdd n)

theorem blockTopLeft_def {m n : ℕ} {R : Type*} (M : Matrix (Fin (m + n)) (Fin (m + n)) R) :
    blockTopLeft M = M.submatrix (Fin.castAdd n) (Fin.castAdd n) := by rfl

/-- Entrywise evaluation of `blockTopLeft`. -/
@[simp]
theorem blockTopLeft_apply {m n : ℕ} {R : Type*} (M : Matrix (Fin (m + n)) (Fin (m + n)) R)
    (i j : Fin m) :
    blockTopLeft M i j = M (Fin.castAdd n i) (Fin.castAdd n j) := by rfl

/-- The bottom-right `n × n` principal submatrix of an `(m + n) × (m + n)` matrix. -/
def blockBotRight {m n : ℕ} {R : Type*} (M : Matrix (Fin (m + n)) (Fin (m + n)) R) :
    Matrix (Fin n) (Fin n) R :=
  M.submatrix (Fin.natAdd m) (Fin.natAdd m)

theorem blockBotRight_def {m n : ℕ} {R : Type*} (M : Matrix (Fin (m + n)) (Fin (m + n)) R) :
    blockBotRight M = M.submatrix (Fin.natAdd m) (Fin.natAdd m) := by rfl

/-- Entrywise evaluation of `blockBotRight`. -/
@[simp]
theorem blockBotRight_apply {m n : ℕ} {R : Type*} (M : Matrix (Fin (m + n)) (Fin (m + n)) R)
    (i j : Fin n) :
    blockBotRight M i j = M (Fin.natAdd m i) (Fin.natAdd m j) := by rfl

/-- For a bounded set of block lower-triangular matrices on `Fin (m + n)` (vanishing on the
top-right `m × n` block), the joint spectral radius equals the maximum of the joint spectral
radii of the `m × m` top-left and `n × n` bottom-right block families. -/
theorem jointSpectralRadius_blockLowerTriangular {m n : ℕ}
    {S : Set (Matrix (Fin (m + n)) (Fin (m + n)) ℝ)} (hS : Bornology.IsBounded S)
    (h0 : ∀ M ∈ S, ∀ (i : Fin m) (j : Fin n), M (Fin.castAdd n i) (Fin.natAdd m j) = 0) :
    Matrix.jointSpectralRadius S =
      max (Matrix.jointSpectralRadius (blockTopLeft '' S))
        (Matrix.jointSpectralRadius (blockBotRight '' S)) := by
  let e : Fin (m + n) ≃ Fin m ⊕ Fin n := finSumFinEquiv.symm
  let S' : Set (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) := Matrix.reindex e e '' S
  have hS' : Bornology.IsBounded S' := by
    obtain ⟨C, hC⟩ := (Matrix.isBounded_iff_bddAbove_linfty_opNorm S).mp hS
    rw [Matrix.isBounded_iff_bddAbove_linfty_opNorm]
    refine ⟨C, ?_⟩
    rintro _ ⟨_, ⟨M, hM, rfl⟩, rfl⟩
    dsimp only
    rw [linfty_opNorm_reindex e M]
    exact hC ⟨M, hM, rfl⟩
  have h0' : ∀ M ∈ S', M.toBlocks₁₂ = 0 := by
    rintro _ ⟨M, hM, rfl⟩
    ext i j
    simp only [Matrix.toBlocks₁₂, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.zero_apply, e, Equiv.symm_symm, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    exact h0 M hM i j
  have h1 : Matrix.toBlocks₁₁ '' S' = blockTopLeft '' S := by
    ext A; simp only [S', Set.mem_image, exists_exists_and_eq_and]
    refine exists_congr fun M ↦ and_congr_right fun _ ↦ ?_
    have : (Matrix.reindex e e M).toBlocks₁₁ = blockTopLeft M := by
      ext i j; simp [Matrix.toBlocks₁₁, Matrix.reindex_apply, e]
    rw [this]
  have h2 : Matrix.toBlocks₂₂ '' S' = blockBotRight '' S := by
    ext A; simp only [S', Set.mem_image, exists_exists_and_eq_and]
    refine exists_congr fun M ↦ and_congr_right fun _ ↦ ?_
    have : (Matrix.reindex e e M).toBlocks₂₂ = blockBotRight M := by
      ext i j; simp [Matrix.toBlocks₂₂, Matrix.reindex_apply, e]
    rw [this]
  rw [← jointSpectralRadius_reindex e S,
    jointSpectralRadius_blockLowerTriangular_sum hS' h0', h1, h2]

/-- A bounded set of strictly lower-triangular real matrices on `Fin m` has joint spectral
radius `0`. -/
theorem jointSpectralRadius_strictlyLowerTriangular_eq_zero {m : ℕ}
    {S : Set (Matrix (Fin m) (Fin m) ℝ)} (hS : Bornology.IsBounded S)
    (hstrict : ∀ M ∈ S, ∀ i j : Fin m, i.1 ≤ j.1 → M i j = 0) :
    Matrix.jointSpectralRadius S = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Matrix.jointSpectralRadius_of_isEmpty S
  · have hband : ∀ (k : ℕ) (f : Fin k → Matrix (Fin m) (Fin m) ℝ), (∀ r, f r ∈ S) →
        ∀ i j : Fin m, i.1 < j.1 + k → (List.ofFn f).prod i j = 0 := by
      intro k
      induction k with
      | zero =>
        intro f _ i j hij
        simp only [List.ofFn_zero, List.prod_nil]
        exact Matrix.one_apply_ne (fun h ↦ by subst h; omega)
      | succ k ih =>
        intro f hf i j hij
        rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        by_cases hil : i.1 ≤ l.1
        · rw [hstrict (f 0) (hf 0) i l hil, zero_mul]
        · rw [ih (fun r ↦ f r.succ) (fun r ↦ hf r.succ) l j (by omega), mul_zero]
    have hsup0 : Matrix.jointProductOpNormSup S m = 0 := by
      refine le_antisymm ?_ (Matrix.jointProductOpNormSup_nonneg S m)
      rw [Matrix.jointProductOpNormSup_def]
      refine Real.sSup_le ?_ le_rfl
      rintro _ ⟨_, _, _, f, hf, rfl⟩
      have hprod0 : (List.ofFn f).prod = 0 := by
        ext i j; exact hband m f hf i j (by omega)
      rw [hprod0, norm_zero]
    refine le_antisymm ?_ (Matrix.jointSpectralRadius_nonneg S)
    calc Matrix.jointSpectralRadius S
        ≤ Matrix.jointProductOpNormSup S m ^ (m : ℝ)⁻¹ :=
          Matrix.jointSpectralRadius_le_jointProductOpNormSup_rpow S hm
      _ = 0 := by rw [hsup0, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]

end Papers.arxiv_2305_07115
