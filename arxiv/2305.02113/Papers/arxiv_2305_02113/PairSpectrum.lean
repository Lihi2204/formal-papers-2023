module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raziel Gartsman, Nati Linial, "On the
   Löwner-John Ellipsoids of the Metric Polytope", arXiv:2305.02113,
   https://arxiv.org/abs/2305.02113, DOI: https://doi.org/10.1007/s00454-024-00703-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2305_02113.InnerObjective
public import Papers.arxiv_2305_02113.PairMatrix

import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Spectral Decomposition, Eigenvalues, and Volume of Symmetric-Group-Invariant Pair Matrices

This module constructs the orthogonal eigenspaces `eigenspaceV1`, `eigenspaceV2`, and
`eigenspaceV3` of `pairOp n α β γ`, proves the complete spectral and characteristic-polynomial
decomposition of `pairMatrix` and `pairOp`, characterizes positive definiteness and positive
semidefiniteness via `eigVal1`, `eigVal2`, `eigVal3`, and computes the Euclidean volume of
`pairEllipsoid` from Raziel Gartsman and Nati Linial, *On the Löwner-John Ellipsoids of the Metric
Polytope* (`arXiv:2305.02113`), under standard Lean axioms.

## Main declarations

- **Star & cycle eigenvectors and orthogonal eigenspaces**: `starVec`, `constVec_inner_starVec`,
  `starVec_inner_constVec`, `starVec_inner`, `cycleVec`, `eigenspaceV1`, `eigenspaceV2`,
  `eigenspaceV3`, `finrank_eigenspaceV1`, `finrank_eigenspaceV2`, `finrank_eigenspaceV3`,
  `eigenspaceV3_three_eq_bot`, `pairOp_mkPair_formula`, `pairOp_constVec`, `pairOp_starVec`,
  `pairOp_starVec_sub`, `pairOp_cycleVec`, `exists_orthogonal_eigenspace_decomp`,
  `norm_sq_eq_of_decomp`, `inner_pairOp_eq_of_decomp`, `norm_sq_pairOp_eq_of_decomp`.
- **Determinant, characteristic polynomial, positivity & ellipsoid volume**: `pairOp_det`,
  `pairMatrix_det`, `pairOp_charpoly`, `pairMatrix_charpoly`, `pairOp_eigenvalue_mem`,
  `pairOp_posDef_iff`, `pairOp_posDef_iff_of_four_le`, `pairOp_posSemidef_iff`, `pairOpEquiv`,
  `pairOpEquiv_symm_of_decomp`, `norm_sq_pairOpEquiv_symm_eq`, `norm_pairOpEquiv_symm_le`,
  `isEllipsoid_pairEllipsoid`, `volumeReal_pairEllipsoid`.

## Source correspondence

Source paper: `arXiv:2305.02113` (`templateArxiv.tex`).
- Theorem 3.2 (`\label{th:eigenvals}`, lines 301–373): `starVec`, `cycleVec`, `eigenspaceV1`,
  `eigenspaceV2`, `eigenspaceV3`, `finrank_eigenspaceV1`, `finrank_eigenspaceV2`,
  `finrank_eigenspaceV3`, `pairOp_det`, `pairOp_charpoly`, `pairMatrix_charpoly`,
  `pairOp_eigenvalue_mem`.
- Section 1.1 ellipsoid volume formula (line 163): `volumeReal_pairEllipsoid`.

## Formalization Notes

None.
-/

public section

open Convex InnerProductSpace Matrix MeasureTheory Metric Module Set
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_2305_02113

/-! ### Eigenspaces, Eigenvalues, and Spectral Decomposition -/

section Eigenspaces

/-- The star vector `s(i) ∈ PairSpace n` supported on pairs containing vertex `i`. -/
noncomputable def starVec (n : ℕ) (i : Fin n) : PairSpace n :=
  WithLp.toLp 2 (fun e ↦ if i ∈ e.1 then (1 : ℝ) else 0)

theorem starVec_def (n : ℕ) (i : Fin n) :
    starVec n i = WithLp.toLp 2 (fun e ↦ if i ∈ e.1 then (1 : ℝ) else 0) := by rfl
@[simp, grind =]
theorem starVec_apply (n : ℕ) (i : Fin n) (e : UnorderedPair n) :
    (starVec n i).ofLp e = if i ∈ e.1 then 1 else 0 := by rfl

theorem sum_starVec (n : ℕ) : ∑ i : Fin n, starVec n i = constVec n 2 := by
  ext e; rw [WithLp.ofLp_sum]
  simp only [Finset.sum_apply, starVec_apply, constVec_apply, Finset.sum_boole]
  have h : Finset.univ.filter (fun i : Fin n ↦ i ∈ e.1) = e.1 := by ext i; simp
  rw [h, e.2]; norm_num

private lemma card_unorderedPair_mem (n : ℕ) (i : Fin n) :
    (Finset.univ.filter (fun e : UnorderedPair n ↦ i ∈ e.1)).card = n - 1 := by
  symm
  calc n - 1 = (Finset.univ.erase i : Finset (Fin n)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    _ = _ := Finset.card_bij (fun j hj ↦ mkPair (Finset.ne_of_mem_erase hj).symm)
        (fun j hj ↦ by simp [mkPair_val])
        (fun j₁ _ j₂ hj₂ heq ↦ by
          rcases (mkPair_eq_iff _ _).1 heq with ⟨-, rfl⟩ | ⟨h1, -⟩
          · rfl
          · exact absurd h1.symm (Finset.ne_of_mem_erase hj₂))
        (fun e he ↦ by
          have hie : i ∈ e.1 := (Finset.mem_filter.1 he).2
          obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (by rw [Finset.card_erase_of_mem hie, e.2])
          have hje : j ∈ e.1.erase i := hj ▸ Finset.mem_singleton_self j
          refine ⟨j, Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hje).1, Finset.mem_univ j⟩,
            Subtype.ext (by rw [mkPair_val, ← Finset.insert_erase hie, hj])⟩)

theorem constVec_inner_starVec (n : ℕ) (c : ℝ) (i : Fin n) :
    ⟪constVec n c, starVec n i⟫_ℝ = c * ((n : ℝ) - 1) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, starVec_apply, constVec_apply]
  have hsum : ∑ e : UnorderedPair n, (if i ∈ e.1 then (1 : ℝ) else 0) * c =
      ((Finset.univ.filter (fun e : UnorderedPair n ↦ i ∈ e.1)).card : ℝ) * c := by
    simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, card_unorderedPair_mem n i, Nat.cast_sub (Fin.pos i), Nat.cast_one, mul_comm]

/-- Inner product of `starVec n i` with a constant vector `constVec n c`. -/
theorem starVec_inner_constVec (n : ℕ) (c : ℝ) (i : Fin n) :
    ⟪starVec n i, constVec n c⟫_ℝ = c * ((n : ℝ) - 1) := by
  rw [real_inner_comm, constVec_inner_starVec]

theorem starVec_inner (n : ℕ) (i j : Fin n) :
    ⟪starVec n i, starVec n j⟫_ℝ = if i = j then (n : ℝ) - 1 else 1 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, starVec_apply]
  by_cases hij : i = j
  · subst hij
    have hsq (e : UnorderedPair n) :
        (if i ∈ e.1 then (1 : ℝ) else 0) * (if i ∈ e.1 then 1 else 0) =
          if i ∈ e.1 then 1 else 0 := by split_ifs <;> norm_num
    simp_rw [hsq, Finset.sum_boole]; simp [card_unorderedPair_mem n i, Nat.cast_sub (Fin.pos i)]
  · rw [ite_eq_right hij, Finset.sum_eq_single (mkPair hij)]
    · simp [mkPair_val]
    · intro e _ he
      have hnot : ¬ (i ∈ e.1 ∧ j ∈ e.1) := fun ⟨hi, hj⟩ ↦ he <| Subtype.ext <|
        (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.2 ⟨hi, Finset.singleton_subset_iff.2 hj⟩)
          (by rw [Finset.card_pair hij, e.2])).symm.trans (mkPair_val hij).symm
      by_cases hi : i ∈ e.1 <;> by_cases hj : j ∈ e.1 <;> simp_all
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Alternating `4`-cycle vector `ξ(i, j, k, l) = e_{ij} - e_{jk} + e_{kl} - e_{il}`. -/
noncomputable def cycleVec {n : ℕ} {i j k l : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hkl : k ≠ l) (hil : i ≠ l) : PairSpace n :=
  EuclideanSpace.single (mkPair hij) 1 - EuclideanSpace.single (mkPair hjk) 1 +
    EuclideanSpace.single (mkPair hkl) 1 - EuclideanSpace.single (mkPair hil) 1

theorem cycleVec_def {n : ℕ} {i j k l : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hkl : k ≠ l) (hil : i ≠ l) :
    cycleVec hij hjk hkl hil =
      EuclideanSpace.single (mkPair hij) 1 - EuclideanSpace.single (mkPair hjk) 1 +
        EuclideanSpace.single (mkPair hkl) 1 - EuclideanSpace.single (mkPair hil) 1 := by rfl
@[simp, grind =]
theorem cycleVec_apply {n : ℕ} {i j k l : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hkl : k ≠ l) (hil : i ≠ l) (e : UnorderedPair n) :
    (cycleVec hij hjk hkl hil).ofLp e =
      (if e = mkPair hij then (1 : ℝ) else 0) - (if e = mkPair hjk then 1 else 0) +
        (if e = mkPair hkl then 1 else 0) - (if e = mkPair hil then 1 else 0) := by
  simp [cycleVec_def]

theorem cycleVec_inner_starVec {n : ℕ} {i j k l : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hkl : k ≠ l) (hil : i ≠ l) (r : Fin n) :
    ⟪starVec n r, cycleVec hij hjk hkl hil⟫_ℝ = 0 := by
  rw [cycleVec_def, inner_sub_right, inner_add_right, inner_sub_right,
    EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
  simp only [starVec_apply, mkPair_val, Finset.mem_insert, Finset.mem_singleton, conj_trivial]
  have hne (a b : Fin n) (hab : a ≠ b) :
      (if r = a ∨ r = b then (1 : ℝ) else 0) =
        (if r = a then 1 else 0) + (if r = b then 1 else 0) := by
    by_cases ha : r = a <;> by_cases hb : r = b <;> simp_all
  rw [hne i j hij, hne j k hjk, hne k l hkl, hne i l hil]; ring

/-- First eigenspace `V₁ = span {constVec n 1}` of `pairOp n α β γ`. -/
noncomputable def eigenspaceV1 (n : ℕ) : Submodule ℝ (PairSpace n) :=
  Submodule.span ℝ {constVec n 1}
/-- Second eigenspace `V₂ = (eigenspaceV1 n)ᗮ ⊓ span (range (starVec n))` of `pairOp`. -/
noncomputable def eigenspaceV2 (n : ℕ) : Submodule ℝ (PairSpace n) :=
  (eigenspaceV1 n)ᗮ ⊓ Submodule.span ℝ (Set.range (starVec n))
/-- Third eigenspace `V₃ = (span (range (starVec n)))ᗮ` of `pairOp n α β γ`. -/
noncomputable def eigenspaceV3 (n : ℕ) : Submodule ℝ (PairSpace n) :=
  (Submodule.span ℝ (Set.range (starVec n)))ᗮ

theorem eigenspaceV1_def (n : ℕ) : eigenspaceV1 n = Submodule.span ℝ {constVec n 1} := by rfl
theorem eigenspaceV2_def (n : ℕ) :
    eigenspaceV2 n = (eigenspaceV1 n)ᗮ ⊓ Submodule.span ℝ (Set.range (starVec n)) := by rfl
theorem eigenspaceV3_def (n : ℕ) :
    eigenspaceV3 n = (Submodule.span ℝ (Set.range (starVec n)))ᗮ := by rfl

@[simp, grind =]
theorem mem_eigenspaceV1_iff {n : ℕ} {x : PairSpace n} :
    x ∈ eigenspaceV1 n ↔ ∃ r : ℝ, x = constVec n r := by
  rw [eigenspaceV1_def, Submodule.mem_span_singleton]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨r, ?_⟩⟩ <;> simpa [constVec_smul] using hr.symm
@[simp, grind =]
theorem mem_eigenspaceV2_iff {n : ℕ} {x : PairSpace n} :
    x ∈ eigenspaceV2 n ↔
      ⟪constVec n 1, x⟫_ℝ = 0 ∧ x ∈ Submodule.span ℝ (Set.range (starVec n)) := by
  rw [eigenspaceV2_def, Submodule.mem_inf, eigenspaceV1_def,
    Submodule.mem_orthogonal_singleton_iff_inner_right]
@[simp, grind =]
theorem mem_eigenspaceV3_iff {n : ℕ} {x : PairSpace n} :
    x ∈ eigenspaceV3 n ↔ ∀ i : Fin n, ⟪starVec n i, x⟫_ℝ = 0 := by
  rw [eigenspaceV3_def, Submodule.mem_orthogonal]
  refine ⟨fun h i ↦ h (starVec n i) (Submodule.subset_span ⟨i, rfl⟩), fun h u hu ↦ ?_⟩
  induction hu using Submodule.span_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact h i
  | zero => exact inner_zero_left x
  | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
  | smul r y _ hy => rw [inner_smul_left, RCLike.conj_to_real, hy, mul_zero]

theorem eigenspaceV1_le_starSpan (n : ℕ) :
    eigenspaceV1 n ≤ Submodule.span ℝ (Set.range (starVec n)) := by
  rw [eigenspaceV1_def, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
  have hconst : constVec n 1 = (1 / 2 : ℝ) • ∑ i : Fin n, starVec n i := by
    rw [sum_starVec, constVec_smul]; norm_num
  rw [hconst]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩)

theorem eigenspaceV1_isOrtho_eigenspaceV2 (n : ℕ) : eigenspaceV1 n ⟂ eigenspaceV2 n :=
  (Submodule.isOrtho_orthogonal_right (eigenspaceV1 n)).mono_right inf_le_left
theorem eigenspaceV1_isOrtho_eigenspaceV3 (n : ℕ) : eigenspaceV1 n ⟂ eigenspaceV3 n :=
  (Submodule.isOrtho_orthogonal_right _).mono_left (eigenspaceV1_le_starSpan n)
theorem eigenspaceV2_isOrtho_eigenspaceV3 (n : ℕ) : eigenspaceV2 n ⟂ eigenspaceV3 n :=
  (Submodule.isOrtho_orthogonal_right _).mono_left inf_le_right
theorem eigenspaceV1_sup_eigenspaceV2 (n : ℕ) :
    eigenspaceV1 n ⊔ eigenspaceV2 n = Submodule.span ℝ (Set.range (starVec n)) :=
  Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (eigenspaceV1_le_starSpan n)
theorem eigenspaceV1_sup_V2_sup_V3 (n : ℕ) :
    eigenspaceV1 n ⊔ eigenspaceV2 n ⊔ eigenspaceV3 n = ⊤ := by
  rw [eigenspaceV1_sup_eigenspaceV2, eigenspaceV3_def]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
theorem finrank_eigenspaceV1 {n : ℕ} (hn : 2 ≤ n) : Module.finrank ℝ (eigenspaceV1 n) = 1 := by
  obtain ⟨e⟩ := nonempty_unorderedPair hn
  exact finrank_span_singleton fun h ↦ by
    have := congrArg (fun z : PairSpace n ↦ z.ofLp e) h; simp at this

/-- For `3 ≤ n`, `{starVec n 0 - starVec n i | i ≠ 0}` is linearly independent. -/
theorem linearIndependent_starVec_sub {n : ℕ} (hn : 3 ≤ n) :
    LinearIndependent ℝ
      (fun i : {i : Fin n // i ≠ ⟨0, by omega⟩} ↦ starVec n ⟨0, by omega⟩ - starVec n i.1) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  let z0 : Fin n := ⟨0, by omega⟩; let S : ℝ := ∑ i : {i : Fin n // i ≠ z0}, c i
  have hcj (k : {i : Fin n // i ≠ z0}) : c k = S := by
    have h0 := congrArg (fun z : PairSpace n ↦ z.ofLp (mkPair k.2.symm)) hc
    rw [WithLp.ofLp_sum] at h0
    simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, starVec_apply,
      mkPair_val, Finset.mem_insert, Finset.mem_singleton, PiLp.zero_apply] at h0
    have heach (i : {i : Fin n // i ≠ z0}) : c i *
        ((if (⟨0, by omega⟩ : Fin n) = z0 ∨ (⟨0, by omega⟩ : Fin n) = k.1 then (1 : ℝ) else 0) -
          (if i.1 = z0 ∨ i.1 = k.1 then 1 else 0)) = c i - (if i = k then c i else 0) := by
      have hz : (⟨0, by omega⟩ : Fin n) = z0 := rfl
      by_cases hik : i = k
      · subst hik; simp [hz]
      · have hne : i.1 ≠ k.1 := fun h ↦ hik (Subtype.ext h)
        simp [hz, i.2, hne, hik]
    simp_rw [heach, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
    linarith
  have hS : S = ((n - 1 : ℕ) : ℝ) * S := by
    calc S = ∑ k : {i : Fin n // i ≠ z0}, c k := rfl
      _ = ∑ _ : {i : Fin n // i ≠ z0}, S := Finset.sum_congr rfl fun k _ ↦ hcj k
      _ = ((n - 1 : ℕ) : ℝ) * S := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin,
            Fintype.card_unique, nsmul_eq_mul]
  have hn1 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - 1)
  have hS0 : S = 0 := by nlinarith
  rw [hcj j, hS0]

theorem starVec_sub_mem_eigenspaceV2 {n : ℕ} (i j : Fin n) :
    starVec n i - starVec n j ∈ eigenspaceV2 n := by
  rw [mem_eigenspaceV2_iff]
  refine ⟨?_, Submodule.sub_mem _ (Submodule.subset_span ⟨i, rfl⟩) (Submodule.subset_span ⟨j, rfl⟩)⟩
  rw [inner_sub_right, constVec_inner_starVec, constVec_inner_starVec, sub_self]

theorem finrank_eigenspaceV2_and_eq_span {n : ℕ} (hn : 3 ≤ n) :
    Module.finrank ℝ (eigenspaceV2 n) = n - 1 ∧
      eigenspaceV2 n = Submodule.span ℝ (Set.range
        (fun i : {i : Fin n // i ≠ ⟨0, by omega⟩} ↦ starVec n ⟨0, by omega⟩ - starVec n i.1)) := by
  let S := Submodule.span ℝ (Set.range (starVec n))
  have hadd := Submodule.finrank_add_inf_finrank_orthogonal (eigenspaceV1_le_starSpan n)
  have hS_le : Module.finrank ℝ S ≤ n := by
    classical
    calc Module.finrank ℝ S ≤ (Set.range (starVec n)).toFinset.card := finrank_span_le_card _
      _ ≤ Fintype.card (Fin n) := by rw [Set.toFinset_range]; exact Finset.card_image_le
      _ = n := Fintype.card_fin n
  have hV1 : Module.finrank ℝ (eigenspaceV1 n) = 1 := finrank_eigenspaceV1 (by omega)
  let W := Submodule.span ℝ (Set.range
    (fun i : {i : Fin n // i ≠ ⟨0, by omega⟩} ↦ starVec n ⟨0, by omega⟩ - starVec n i.1))
  have hW_le : W ≤ eigenspaceV2 n := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact starVec_sub_mem_eigenspaceV2 _ _
  have hW_dim : Module.finrank ℝ W = n - 1 := by
    rw [finrank_span_eq_card (linearIndependent_starVec_sub hn), Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_unique]
  have hdim_le : n - 1 ≤ Module.finrank ℝ (eigenspaceV2 n) := hW_dim ▸ Submodule.finrank_mono hW_le
  have hdim : Module.finrank ℝ (eigenspaceV2 n) = n - 1 := by
    change Module.finrank ℝ (eigenspaceV1 n) + Module.finrank ℝ (eigenspaceV2 n) =
      Module.finrank ℝ S at hadd; omega
  exact ⟨hdim, (Submodule.eq_of_le_of_finrank_eq hW_le (hW_dim.trans hdim.symm)).symm⟩

theorem finrank_eigenspaceV2 {n : ℕ} (hn : 3 ≤ n) : Module.finrank ℝ (eigenspaceV2 n) = n - 1 :=
  (finrank_eigenspaceV2_and_eq_span hn).1

theorem finrank_eigenspaceV3 {n : ℕ} (hn : 3 ≤ n) :
    Module.finrank ℝ (eigenspaceV3 n) = n.choose 2 - n := by
  let S := Submodule.span ℝ (Set.range (starVec n))
  have h1 := Submodule.finrank_add_inf_finrank_orthogonal (eigenspaceV1_le_starSpan n)
  have h2 := Submodule.finrank_add_finrank_orthogonal S
  change Module.finrank ℝ (eigenspaceV1 n) + Module.finrank ℝ (eigenspaceV2 n) =
    Module.finrank ℝ S at h1
  change Module.finrank ℝ S + Module.finrank ℝ (eigenspaceV3 n) =
    Module.finrank ℝ (PairSpace n) at h2
  rw [finrank_eigenspaceV1 (by omega), finrank_eigenspaceV2 hn] at h1
  rw [← h1, finrank_pairSpace] at h2; omega

@[simp]
theorem eigenspaceV3_three_eq_bot : eigenspaceV3 3 = ⊥ := by
  rw [← Submodule.finrank_eq_zero, finrank_eigenspaceV3 le_rfl]; norm_num

private lemma pairMatrix_mkPair_expansion {n : ℕ} (α β γ : ℝ) {i j : Fin n} (hij : i ≠ j)
    (f : UnorderedPair n) :
    pairMatrix n α β γ (mkPair hij) f =
      γ + (β - γ) * ((if i ∈ f.1 then (1 : ℝ) else 0) + (if j ∈ f.1 then 1 else 0)) +
        eigVal3 α β γ * (if mkPair hij = f then 1 else 0) := by
  rw [eigVal3_def]
  by_cases hi : i ∈ f.1 <;> by_cases hj : j ∈ f.1
  · have heq : mkPair hij = f := Subtype.ext <| (mkPair_val hij).trans
      (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.2 ⟨hi, Finset.singleton_subset_iff.2 hj⟩)
        (by rw [Finset.card_pair hij, f.2]))
    subst heq; simp; ring
  · have hinter : (mkPair hij).1 ∩ f.1 = {i} := by
      ext x; simp only [mkPair_val, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hxf⟩ ↦ hx.elim id fun h ↦ absurd (h ▸ hxf) hj, fun h ↦ ⟨Or.inl h, h ▸ hi⟩⟩
    rw [pairMatrix_adj _ _ _ (by rw [hinter, Finset.card_singleton])]
    simp [hi, hj, show mkPair hij ≠ f from fun h ↦ hj (h ▸ by simp)]
  · have hinter : (mkPair hij).1 ∩ f.1 = {j} := by
      ext x; simp only [mkPair_val, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hxf⟩ ↦ hx.elim (fun h ↦ absurd (h ▸ hxf) hi) id, fun h ↦ ⟨Or.inr h, h ▸ hj⟩⟩
    rw [pairMatrix_adj _ _ _ (by rw [hinter, Finset.card_singleton])]
    simp [hi, hj, show mkPair hij ≠ f from fun h ↦ hi (h ▸ by simp)]
  · have hdisj : Disjoint (mkPair hij).1 f.1 := Finset.disjoint_left.2 fun x hx hxf ↦ by
      simp only [mkPair_val, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> contradiction
    rw [pairMatrix_disj _ _ _ hdisj]
    simp [hi, hj, show mkPair hij ≠ f from fun h ↦ hi (h ▸ by simp)]

/-- Coordinate expansion of `pairOp n α β γ x` at `mkPair hij` via `constVec` and `starVec`. -/
theorem pairOp_mkPair_formula {n : ℕ} (α β γ : ℝ) (x : PairSpace n) {i j : Fin n}
    (hij : i ≠ j) :
    (pairOp n α β γ x).ofLp (mkPair hij) =
      γ * ⟪constVec n 1, x⟫_ℝ + (β - γ) * (⟪starVec n i, x⟫_ℝ + ⟪starVec n j, x⟫_ℝ) +
        eigVal3 α β γ * x.ofLp (mkPair hij) := by
  rw [pairOp_apply]
  simp_rw [pairMatrix_mkPair_expansion α β γ hij, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ f : UnorderedPair n, γ * x.ofLp f = γ * ⟪constVec n 1, x⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, constVec_apply, mul_one,
      Finset.mul_sum]
  have h2 : ∑ f : UnorderedPair n, (β - γ) * ((if i ∈ f.1 then (1 : ℝ) else 0) +
      (if j ∈ f.1 then 1 else 0)) * x.ofLp f =
      (β - γ) * (⟪starVec n i, x⟫_ℝ + ⟪starVec n j, x⟫_ℝ) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, starVec_apply,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ ↦ by ring
  have h3 : ∑ f : UnorderedPair n, eigVal3 α β γ * (if mkPair hij = f then (1 : ℝ) else 0) *
      x.ofLp f = eigVal3 α β γ * x.ofLp (mkPair hij) := by
    rw [Finset.sum_eq_single (mkPair hij)] <;> simp +contextual [eq_comm]
  rw [h1, h2, h3]

theorem pairOp_constVec (n : ℕ) (α β γ c : ℝ) :
    pairOp n α β γ (constVec n c) = eigVal1 n α β γ • constVec n c := by
  ext e; obtain ⟨i, j, hij, rfl⟩ := exists_mkPair e
  have hn2 : 2 ≤ n := by
    calc 2 = (mkPair hij).1.card := (mkPair hij).2.symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  have hc1 : ⟪constVec n 1, constVec n c⟫_ℝ = (n.choose 2 : ℝ) * c := by
    simp [PiLp.inner_apply, Finset.sum_const, nsmul_eq_mul]
  rw [pairOp_mkPair_formula, hc1, starVec_inner_constVec, starVec_inner_constVec, PiLp.smul_apply,
    smul_eq_mul, constVec_apply, eigVal1_eq_ratPoly hn2, eigVal3_def, choose_two_cast]; ring

theorem pairOp_starVec (n : ℕ) (α β γ : ℝ) (r : Fin n) :
    pairOp n α β γ (starVec n r) =
      eigVal2 n α β γ • starVec n r + constVec n (2 * β + ((n : ℝ) - 3) * γ) := by
  ext e; obtain ⟨i, j, hij, rfl⟩ := exists_mkPair e
  rw [pairOp_mkPair_formula, constVec_inner_starVec, starVec_inner, starVec_inner,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, starVec_apply, constVec_apply,
    eigVal2_def, eigVal3_def]
  simp only [mkPair_val, Finset.mem_insert, Finset.mem_singleton]
  by_cases hri : i = r <;> by_cases hrj : j = r
  · exact absurd (hri.trans hrj.symm) hij
  · simp [hri, hrj]; ring
  · simp [hri, hrj]; ring
  · simp [hri, hrj, Ne.symm hri, Ne.symm hrj]; ring

theorem pairOp_starVec_sub {n : ℕ} (α β γ : ℝ) (i j : Fin n) :
    pairOp n α β γ (starVec n i - starVec n j) = eigVal2 n α β γ • (starVec n i - starVec n j) := by
  rw [map_sub, pairOp_starVec, pairOp_starVec]; module

theorem pairOp_cycleVec {n : ℕ} (α β γ : ℝ) {i j k l : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hkl : k ≠ l) (hil : i ≠ l) :
    pairOp n α β γ (cycleVec hij hjk hkl hil) = eigVal3 α β γ • cycleVec hij hjk hkl hil := by
  ext e; obtain ⟨a, b, hab, rfl⟩ := exists_mkPair e
  have hc : ⟪constVec n 1, cycleVec hij hjk hkl hil⟫_ℝ = 0 := by
    rw [cycleVec_def, inner_sub_right, inner_add_right, inner_sub_right]
    simp [EuclideanSpace.inner_single_right]
  rw [pairOp_mkPair_formula, hc, cycleVec_inner_starVec, cycleVec_inner_starVec,
    PiLp.smul_apply, smul_eq_mul]; ring

theorem pairOp_eq_smul_of_mem_eigenspaceV1 {n : ℕ} (α β γ : ℝ) {x : PairSpace n}
    (hx : x ∈ eigenspaceV1 n) : pairOp n α β γ x = eigVal1 n α β γ • x := by
  obtain ⟨r, rfl⟩ := mem_eigenspaceV1_iff.1 hx; exact pairOp_constVec n α β γ r

theorem pairOp_eq_smul_of_mem_eigenspaceV2 {n : ℕ} (α β γ : ℝ) {x : PairSpace n}
    (hx : x ∈ eigenspaceV2 n) : pairOp n α β γ x = eigVal2 n α β γ • x := by
  by_cases hn3 : 3 ≤ n
  · rw [(finrank_eigenspaceV2_and_eq_span hn3).2] at hx
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact pairOp_starVec_sub α β γ _ _
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, hy, hz, smul_add]
    | smul r y _ hy => rw [map_smul, hy, smul_comm]
  · have hx0 : x = 0 := by
      rcases Nat.lt_trichotomy n 2 with hn2 | rfl | hn2
      · have hcard : Fintype.card (UnorderedPair n) = 0 := by
          rw [card_unorderedPair]; interval_cases n <;> norm_num
        exact PiLp.ext fun e ↦ absurd (Fintype.card_pos_iff.2 ⟨e⟩) (by omega)
      · have hS1 : Submodule.span ℝ (Set.range (starVec 2)) ≤ eigenspaceV1 2 := by
          rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
          refine mem_eigenspaceV1_iff.2 ⟨1, PiLp.ext fun e ↦ ?_⟩
          have he : i ∈ e.1 := by
            by_contra hi
            have hle : e.1.card ≤ (Finset.univ.erase i : Finset (Fin 2)).card :=
              Finset.card_le_card fun z hz ↦
                Finset.mem_erase.2 ⟨fun hzi ↦ hi (hzi ▸ hz), Finset.mem_univ z⟩
            have hce : (Finset.univ.erase i : Finset (Fin 2)).card = 1 := by simp
            have := e.2; omega
          simp [he]
        have hmem : x ∈ eigenspaceV1 2 ⊓ eigenspaceV2 2 := ⟨hS1 (mem_eigenspaceV2_iff.1 hx).2, hx⟩
        rwa [(eigenspaceV1_isOrtho_eigenspaceV2 2).disjoint.eq_bot, Submodule.mem_bot] at hmem
      · omega
    subst hx0; simp

theorem pairOp_eq_smul_of_mem_eigenspaceV3 {n : ℕ} (α β γ : ℝ) {x : PairSpace n}
    (hx : x ∈ eigenspaceV3 n) : pairOp n α β γ x = eigVal3 α β γ • x := by
  ext e; obtain ⟨i, j, hij, rfl⟩ := exists_mkPair e
  have h1 : ⟪constVec n 1, x⟫_ℝ = 0 :=
    (eigenspaceV1_isOrtho_eigenspaceV3 n).inner_eq (Submodule.subset_span (Set.mem_singleton _)) hx
  rw [pairOp_mkPair_formula, h1, mem_eigenspaceV3_iff.1 hx i, mem_eigenspaceV3_iff.1 hx j,
    PiLp.smul_apply, smul_eq_mul]; ring

theorem exists_orthogonal_eigenspace_decomp (n : ℕ) (x : PairSpace n) :
    ∃ x₁ ∈ eigenspaceV1 n, ∃ x₂ ∈ eigenspaceV2 n, ∃ x₃ ∈ eigenspaceV3 n, x = x₁ + x₂ + x₃ := by
  have hx : x ∈ eigenspaceV1 n ⊔ eigenspaceV2 n ⊔ eigenspaceV3 n := by
    rw [eigenspaceV1_sup_V2_sup_V3]; exact Submodule.mem_top
  obtain ⟨x₁₂, hx₁₂, x₃, hx₃, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.1 hx₁₂
  exact ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, rfl⟩

theorem norm_sq_eq_of_decomp {n : ℕ} {x₁ x₂ x₃ : PairSpace n}
    (hx₁ : x₁ ∈ eigenspaceV1 n) (hx₂ : x₂ ∈ eigenspaceV2 n) (hx₃ : x₃ ∈ eigenspaceV3 n) :
    ‖x₁ + x₂ + x₃‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 + ‖x₃‖ ^ 2 := by
  have h12 := (eigenspaceV1_isOrtho_eigenspaceV2 n).inner_eq hx₁ hx₂
  have h13 := (eigenspaceV1_isOrtho_eigenspaceV3 n).inner_eq hx₁ hx₃
  have h23 := (eigenspaceV2_isOrtho_eigenspaceV3 n).inner_eq hx₂ hx₃
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, h12, h13, h23]; ring

theorem inner_pairOp_eq_of_decomp {n : ℕ} (α β γ : ℝ) {x₁ x₂ x₃ : PairSpace n}
    (hx₁ : x₁ ∈ eigenspaceV1 n) (hx₂ : x₂ ∈ eigenspaceV2 n) (hx₃ : x₃ ∈ eigenspaceV3 n) :
    ⟪x₁ + x₂ + x₃, pairOp n α β γ (x₁ + x₂ + x₃)⟫_ℝ =
      eigVal1 n α β γ * ‖x₁‖ ^ 2 + eigVal2 n α β γ * ‖x₂‖ ^ 2 + eigVal3 α β γ * ‖x₃‖ ^ 2 := by
  have h12 := (eigenspaceV1_isOrtho_eigenspaceV2 n).inner_eq hx₁ hx₂
  have h13 := (eigenspaceV1_isOrtho_eigenspaceV3 n).inner_eq hx₁ hx₃
  have h23 := (eigenspaceV2_isOrtho_eigenspaceV3 n).inner_eq hx₂ hx₃
  have h21 : ⟪x₂, x₁⟫_ℝ = 0 := real_inner_comm x₂ x₁ ▸ h12
  have h31 : ⟪x₃, x₁⟫_ℝ = 0 := real_inner_comm x₃ x₁ ▸ h13
  have h32 : ⟪x₃, x₂⟫_ℝ = 0 := real_inner_comm x₃ x₂ ▸ h23
  rw [map_add, map_add, pairOp_eq_smul_of_mem_eigenspaceV1 α β γ hx₁,
    pairOp_eq_smul_of_mem_eigenspaceV2 α β γ hx₂, pairOp_eq_smul_of_mem_eigenspaceV3 α β γ hx₃]
  simp only [inner_add_left, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
    h12, h13, h23, h21, h31, h32]; ring

theorem norm_sq_pairOp_eq_of_decomp {n : ℕ} (α β γ : ℝ) {x₁ x₂ x₃ : PairSpace n}
    (hx₁ : x₁ ∈ eigenspaceV1 n) (hx₂ : x₂ ∈ eigenspaceV2 n) (hx₃ : x₃ ∈ eigenspaceV3 n) :
    ‖pairOp n α β γ (x₁ + x₂ + x₃)‖ ^ 2 =
      eigVal1 n α β γ ^ 2 * ‖x₁‖ ^ 2 + eigVal2 n α β γ ^ 2 * ‖x₂‖ ^ 2 +
        eigVal3 α β γ ^ 2 * ‖x₃‖ ^ 2 := by
  rw [map_add, map_add, pairOp_eq_smul_of_mem_eigenspaceV1 α β γ hx₁,
    pairOp_eq_smul_of_mem_eigenspaceV2 α β γ hx₂, pairOp_eq_smul_of_mem_eigenspaceV3 α β γ hx₃,
    norm_sq_eq_of_decomp (Submodule.smul_mem _ _ hx₁) (Submodule.smul_mem _ _ hx₂)
      (Submodule.smul_mem _ _ hx₃)]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private noncomputable def eigBasis {n : ℕ} (hn : 3 ≤ n) :
    Basis (Fin (Module.finrank ℝ (eigenspaceV1 n)) ⊕
      Fin (Module.finrank ℝ (eigenspaceV2 n)) ⊕
      Fin (Module.finrank ℝ (eigenspaceV3 n))) ℝ (PairSpace n) :=
  let b₁ := stdOrthonormalBasis ℝ (eigenspaceV1 n)
  let b₂ := stdOrthonormalBasis ℝ (eigenspaceV2 n)
  let b₃ := stdOrthonormalBasis ℝ (eigenspaceV3 n)
  let vec := Sum.elim (fun i ↦ (b₁ i : PairSpace n))
    (Sum.elim (fun i ↦ (b₂ i : PairSpace n)) (fun i ↦ (b₃ i : PairSpace n)))
  have horth : Orthonormal ℝ vec := orthonormal_iff_ite.2 fun p q ↦ by
    rcases p with i | (i | i) <;> rcases q with j | (j | j)
    · simpa [vec] using (orthonormal_iff_ite.1 b₁.orthonormal) i j
    · exact (eigenspaceV1_isOrtho_eigenspaceV2 n).inner_eq (b₁ i).2 (b₂ j).2
    · exact (eigenspaceV1_isOrtho_eigenspaceV3 n).inner_eq (b₁ i).2 (b₃ j).2
    · dsimp [vec]; rw [real_inner_comm]
      exact (eigenspaceV1_isOrtho_eigenspaceV2 n).inner_eq (b₁ j).2 (b₂ i).2
    · simpa [vec] using (orthonormal_iff_ite.1 b₂.orthonormal) i j
    · exact (eigenspaceV2_isOrtho_eigenspaceV3 n).inner_eq (b₂ i).2 (b₃ j).2
    · dsimp [vec]; rw [real_inner_comm]
      exact (eigenspaceV1_isOrtho_eigenspaceV3 n).inner_eq (b₁ j).2 (b₃ i).2
    · dsimp [vec]; rw [real_inner_comm]
      exact (eigenspaceV2_isOrtho_eigenspaceV3 n).inner_eq (b₂ j).2 (b₃ i).2
    · simpa [vec] using (orthonormal_iff_ite.1 b₃.orthonormal) i j
  have : Nonempty (Fin (Module.finrank ℝ (eigenspaceV1 n)) ⊕
      Fin (Module.finrank ℝ (eigenspaceV2 n)) ⊕ Fin (Module.finrank ℝ (eigenspaceV3 n))) :=
    ⟨Sum.inl ⟨0, by rw [finrank_eigenspaceV1 (by omega)]; omega⟩⟩
  have hcard : Fintype.card (Fin (Module.finrank ℝ (eigenspaceV1 n)) ⊕
      Fin (Module.finrank ℝ (eigenspaceV2 n)) ⊕ Fin (Module.finrank ℝ (eigenspaceV3 n))) =
      Module.finrank ℝ (PairSpace n) := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      finrank_eigenspaceV1 (by omega), finrank_eigenspaceV2 hn, finrank_eigenspaceV3 hn,
      finrank_pairSpace]
    have hle : n ≤ n.choose 2 := by
      have : 2 * n ≤ n * (n - 1) := (Nat.mul_comm 2 n).trans_le (Nat.mul_le_mul_left n (by omega))
      rw [Nat.choose_two_right]; omega
    omega
  basisOfOrthonormalOfCardEqFinrank horth hcard

private lemma toMatrix_eigBasis {n : ℕ} (hn : 3 ≤ n) (α β γ : ℝ) :
    LinearMap.toMatrix (eigBasis hn) (eigBasis hn) (pairOp n α β γ) =
      Matrix.diagonal (Sum.elim (fun _ ↦ eigVal1 n α β γ)
        (Sum.elim (fun _ ↦ eigVal2 n α β γ) (fun _ ↦ eigVal3 α β γ))) := by
  classical
  have hvec (p) : pairOp n α β γ (eigBasis hn p) =
      (Sum.elim (fun _ ↦ eigVal1 n α β γ)
        (Sum.elim (fun _ ↦ eigVal2 n α β γ) (fun _ ↦ eigVal3 α β γ)) p) • eigBasis hn p := by
    rcases p with i | (i | i)
    · simpa [eigBasis] using pairOp_eq_smul_of_mem_eigenspaceV1 α β γ
        (stdOrthonormalBasis ℝ (eigenspaceV1 n) i).2
    · simpa [eigBasis] using pairOp_eq_smul_of_mem_eigenspaceV2 α β γ
        (stdOrthonormalBasis ℝ (eigenspaceV2 n) i).2
    · simpa [eigBasis] using pairOp_eq_smul_of_mem_eigenspaceV3 α β γ
        (stdOrthonormalBasis ℝ (eigenspaceV3 n) i).2
  ext p q
  rw [LinearMap.toMatrix_apply, hvec q, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    (eigBasis hn).repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
  by_cases hpq : p = q <;> simp [hpq, eq_comm]

/-- Determinant of `pairOp n α β γ` (`3 ≤ n`). -/
theorem pairOp_det {n : ℕ} (hn : 3 ≤ n) (α β γ : ℝ) :
    (pairOp n α β γ).det = innerDetProd n α β γ := by
  rw [← LinearMap.det_toMatrix (eigBasis hn), toMatrix_eigBasis hn, Matrix.det_diagonal,
    Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [finrank_eigenspaceV1 (by omega), finrank_eigenspaceV2 hn, finrank_eigenspaceV3 hn, pow_one,
    innerDetProd_def, mul_assoc]
theorem pairMatrix_det {n : ℕ} (hn : 3 ≤ n) (α β γ : ℝ) :
    (pairMatrix n α β γ).det = innerDetProd n α β γ := by
  rw [← toMatrix_pairOp, LinearMap.det_toMatrix, pairOp_det hn]

/-- Characteristic polynomial of `pairOp n α β γ` (`3 ≤ n`). -/
theorem pairOp_charpoly {n : ℕ} (hn : 3 ≤ n) (α β γ : ℝ) :
    (pairOp n α β γ).charpoly = (Polynomial.X - Polynomial.C (eigVal1 n α β γ)) *
      (Polynomial.X - Polynomial.C (eigVal2 n α β γ)) ^ (n - 1) *
      (Polynomial.X - Polynomial.C (eigVal3 α β γ)) ^ (n.choose 2 - n) := by
  rw [← LinearMap.charpoly_toMatrix (pairOp n α β γ) (eigBasis hn), toMatrix_eigBasis hn,
    Matrix.charpoly_diagonal, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [finrank_eigenspaceV1 (by omega), finrank_eigenspaceV2 hn, finrank_eigenspaceV3 hn, pow_one,
    mul_assoc]
theorem pairMatrix_charpoly {n : ℕ} (hn : 3 ≤ n) (α β γ : ℝ) :
    (pairMatrix n α β γ).charpoly = (Polynomial.X - Polynomial.C (eigVal1 n α β γ)) *
      (Polynomial.X - Polynomial.C (eigVal2 n α β γ)) ^ (n - 1) *
      (Polynomial.X - Polynomial.C (eigVal3 α β γ)) ^ (n.choose 2 - n) := by
  rw [← toMatrix_pairOp, LinearMap.charpoly_toMatrix, pairOp_charpoly hn]

/-- Every eigenvalue of `pairOp n α β γ` (`3 ≤ n`) is `eigVal1`, `eigVal2`, or (`4 ≤ n`)
`eigVal3`. -/
theorem pairOp_eigenvalue_mem {n : ℕ} (hn : 3 ≤ n) {α β γ μ : ℝ}
    (hμ : Module.End.HasEigenvalue (pairOp n α β γ) μ) :
    μ = eigVal1 n α β γ ∨ μ = eigVal2 n α β γ ∨ (4 ≤ n ∧ μ = eigVal3 α β γ) := by
  obtain ⟨x, hx_eig, hx0⟩ := hμ.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hx_eig
  obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, rfl⟩ := exists_orthogonal_eigenspace_decomp n x
  have hsum : (eigVal1 n α β γ - μ) • x₁ + (eigVal2 n α β γ - μ) • x₂ +
      (eigVal3 α β γ - μ) • x₃ = 0 := by
    rw [← sub_eq_zero] at hx_eig
    have h1 : pairOp n α β γ (x₁ + x₂ + x₃) =
        eigVal1 n α β γ • x₁ + eigVal2 n α β γ • x₂ + eigVal3 α β γ • x₃ := by
      rw [map_add, map_add, pairOp_eq_smul_of_mem_eigenspaceV1 α β γ hx₁,
        pairOp_eq_smul_of_mem_eigenspaceV2 α β γ hx₂, pairOp_eq_smul_of_mem_eigenspaceV3 α β γ hx₃]
    calc _ = pairOp n α β γ (x₁ + x₂ + x₃) - μ • (x₁ + x₂ + x₃) := by rw [h1]; module
      _ = 0 := hx_eig
  have h12 := (eigenspaceV1_isOrtho_eigenspaceV2 n).inner_eq hx₁ hx₂
  have h13 := (eigenspaceV1_isOrtho_eigenspaceV3 n).inner_eq hx₁ hx₃
  have h23 := (eigenspaceV2_isOrtho_eigenspaceV3 n).inner_eq hx₂ hx₃
  have h21 : ⟪x₂, x₁⟫_ℝ = 0 := real_inner_comm x₂ x₁ ▸ h12
  have h31 : ⟪x₃, x₁⟫_ℝ = 0 := real_inner_comm x₃ x₁ ▸ h13
  have h32 : ⟪x₃, x₂⟫_ℝ = 0 := real_inner_comm x₃ x₂ ▸ h23
  by_cases h1 : ‖x₁‖ ^ 2 ≠ 0
  · left; have hi := congrArg (fun z ↦ ⟪x₁, z⟫_ℝ) hsum
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, h12, h13,
      mul_zero, add_zero, inner_zero_right] at hi; linarith [(mul_eq_zero.1 hi).resolve_right h1]
  · by_cases h2 : ‖x₂‖ ^ 2 ≠ 0
    · right; left; have hi := congrArg (fun z ↦ ⟪x₂, z⟫_ℝ) hsum
      simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, h21, h23,
        mul_zero, zero_add, add_zero, inner_zero_right] at hi
      linarith [(mul_eq_zero.1 hi).resolve_right h2]
    · right; right; push Not at h1 h2
      have h3 : ‖x₃‖ ^ 2 ≠ 0 := by
        have hpos : 0 < ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 + ‖x₃‖ ^ 2 := by
          rw [← norm_sq_eq_of_decomp hx₁ hx₂ hx₃]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.2 hx0)
        linarith
      have hn4 : 4 ≤ n := by
        by_contra hlt; have hn3 : n = 3 := by omega
        subst hn3; rw [eigenspaceV3_three_eq_bot, Submodule.mem_bot] at hx₃; simp [hx₃] at h3
      have hi := congrArg (fun z ↦ ⟪x₃, z⟫_ℝ) hsum
      simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, h31, h32,
        mul_zero, zero_add, inner_zero_right] at hi
      exact ⟨hn4, by linarith [(mul_eq_zero.1 hi).resolve_right h3]⟩

private lemma pos_of_eigenvector_pos {n : ℕ} {α β γ μ : ℝ} {v : PairSpace n} (hv : v ≠ 0)
    (heig : pairOp n α β γ v = μ • v) (hpos : 0 < ⟪v, pairOp n α β γ v⟫_ℝ) : 0 < μ := by
  rw [heig, inner_smul_right, real_inner_self_eq_norm_sq] at hpos
  exact (mul_pos_iff_of_pos_right (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hv))).1 hpos

private lemma mul_sq_nonneg_of_eigVal3 {n : ℕ} (hn : 3 ≤ n) {α β γ : ℝ}
    (h3 : 4 ≤ n → 0 ≤ eigVal3 α β γ) {x₃ : PairSpace n} (hx₃ : x₃ ∈ eigenspaceV3 n) :
    0 ≤ eigVal3 α β γ * ‖x₃‖ ^ 2 := by
  obtain rfl | hn4 := eq_or_lt_of_le hn
  · rw [eigenspaceV3_three_eq_bot, Submodule.mem_bot] at hx₃; simp [hx₃]
  · exact mul_nonneg (h3 hn4) (sq_nonneg _)

theorem pairOp_posDef_iff {n : ℕ} (hn : 3 ≤ n) (α β γ : ℝ) :
    (∀ x ≠ 0, 0 < ⟪x, pairOp n α β γ x⟫_ℝ) ↔
      0 < eigVal1 n α β γ ∧ 0 < eigVal2 n α β γ ∧ (4 ≤ n → 0 < eigVal3 α β γ) := by
  constructor
  · intro hpos; refine ⟨?_, ?_, fun hn4 ↦ ?_⟩
    · obtain ⟨e⟩ := nonempty_unorderedPair (by omega : 2 ≤ n)
      have hc0 : constVec n 1 ≠ 0 := fun h ↦ by
        have := congrArg (fun z : PairSpace n ↦ z.ofLp e) h; simp at this
      exact pos_of_eigenvector_pos hc0 (pairOp_constVec n α β γ 1) (hpos _ hc0)
    · let p₀ : Fin n := ⟨0, by omega⟩; let p₁ : Fin n := ⟨1, by omega⟩
      let p₂ : Fin n := ⟨2, by omega⟩
      have h02 : p₀ ≠ p₂ := by simp [p₀, p₂, Fin.ext_iff]
      have hs0 : starVec n p₀ - starVec n p₁ ≠ 0 := fun h ↦ by
        have := congrArg (fun z : PairSpace n ↦ z.ofLp (mkPair h02)) h
        simp [mkPair_val, show p₁ ≠ p₂ by simp [p₁, p₂, Fin.ext_iff],
          show p₁ ≠ p₀ by simp [p₁, p₀, Fin.ext_iff]] at this
      exact pos_of_eigenvector_pos hs0 (pairOp_starVec_sub α β γ p₀ p₁) (hpos _ hs0)
    · let p₀ : Fin n := ⟨0, by omega⟩; let p₁ : Fin n := ⟨1, by omega⟩
      let p₂ : Fin n := ⟨2, by omega⟩; let p₃ : Fin n := ⟨3, by omega⟩
      have h01 : p₀ ≠ p₁ := by simp [p₀, p₁, Fin.ext_iff]
      have h12 : p₁ ≠ p₂ := by simp [p₁, p₂, Fin.ext_iff]
      have h23 : p₂ ≠ p₃ := by simp [p₂, p₃, Fin.ext_iff]
      have h03 : p₀ ≠ p₃ := by simp [p₀, p₃, Fin.ext_iff]
      have hcy0 : cycleVec h01 h12 h23 h03 ≠ 0 := fun h ↦ by
        have hne {a b : Fin n} (hab : a ≠ b) (ha : a ≠ p₀ ∧ a ≠ p₁ ∨ b ≠ p₀ ∧ b ≠ p₁) :
            mkPair h01 ≠ mkPair hab := fun heq ↦ by
          have hs : (mkPair hab).1 ⊆ (mkPair h01).1 := by rw [heq]
          simp only [mkPair_val, Finset.insert_subset_iff, Finset.singleton_subset_iff,
            Finset.mem_insert, Finset.mem_singleton] at hs
          rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hs with ⟨ha | ha, hb | hb⟩ <;> simp_all
        have := congrArg (fun z : PairSpace n ↦ z.ofLp (mkPair h01)) h
        have hc1 := hne h12 (Or.inr ⟨by simp [p₀, p₂, Fin.ext_iff], by simp [p₁, p₂, Fin.ext_iff]⟩)
        have hc2 := hne h23 (Or.inl ⟨by simp [p₀, p₂, Fin.ext_iff], by simp [p₁, p₂, Fin.ext_iff]⟩)
        have hc3 := hne h03 (Or.inr ⟨by simp [p₀, p₃, Fin.ext_iff], by simp [p₁, p₃, Fin.ext_iff]⟩)
        simp [hc1, hc2, hc3] at this
      exact pos_of_eigenvector_pos hcy0 (pairOp_cycleVec α β γ h01 h12 h23 h03) (hpos _ hcy0)
  · rintro ⟨h1, h2, h3⟩ x hx0
    obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, rfl⟩ := exists_orthogonal_eigenspace_decomp n x
    rw [inner_pairOp_eq_of_decomp α β γ hx₁ hx₂ hx₃]
    have hnorm : 0 < ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 + ‖x₃‖ ^ 2 := by
      rw [← norm_sq_eq_of_decomp hx₁ hx₂ hx₃]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.2 hx0)
    have h3t := mul_sq_nonneg_of_eigVal3 hn (fun hn4 ↦ (h3 hn4).le) hx₃
    by_cases h10 : ‖x₁‖ ^ 2 = 0
    · by_cases h20 : ‖x₂‖ ^ 2 = 0
      · have h30 : 0 < ‖x₃‖ ^ 2 := by linarith
        have hn4 : 4 ≤ n := by
          by_contra hlt; have hn3 : n = 3 := by omega
          subst hn3; rw [eigenspaceV3_three_eq_bot, Submodule.mem_bot] at hx₃; simp [hx₃] at h30
        nlinarith [mul_pos (h3 hn4) h30, sq_nonneg ‖x₁‖, sq_nonneg ‖x₂‖]
      · nlinarith [mul_pos h2 (lt_of_le_of_ne (sq_nonneg _) (Ne.symm h20))]
    · nlinarith [mul_pos h1 (lt_of_le_of_ne (sq_nonneg _) (Ne.symm h10)), sq_nonneg ‖x₂‖]

theorem pairOp_posDef_iff_of_four_le {n : ℕ} (hn : 4 ≤ n) (α β γ : ℝ) :
    (∀ x ≠ 0, 0 < ⟪x, pairOp n α β γ x⟫_ℝ) ↔
      0 < eigVal1 n α β γ ∧ 0 < eigVal2 n α β γ ∧ 0 < eigVal3 α β γ := by
  rw [pairOp_posDef_iff (by omega)]
  exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, b, c hn⟩, fun ⟨a, b, c⟩ ↦ ⟨a, b, fun _ ↦ c⟩⟩

theorem pairOp_posSemidef_iff {n : ℕ} (hn : 3 ≤ n) (α β γ : ℝ) :
    (∀ x : PairSpace n, 0 ≤ ⟪x, pairOp n α β γ x⟫_ℝ) ↔
      0 ≤ eigVal1 n α β γ ∧ 0 ≤ eigVal2 n α β γ ∧ (4 ≤ n → 0 ≤ eigVal3 α β γ) := by
  constructor
  · intro hpsd
    have hε (ε : ℝ) (hε : 0 < ε) : 0 < eigVal1 n (α + ε) β γ ∧
        0 < eigVal2 n (α + ε) β γ ∧ (4 ≤ n → 0 < eigVal3 (α + ε) β γ) := by
      rw [← pairOp_posDef_iff hn]; intro x hx0
      have hsplit : pairOp n (α + ε) β γ x = pairOp n α β γ x + ε • x := by
        ext e; rw [pairOp_apply, PiLp.add_apply, pairOp_apply, PiLp.smul_apply, smul_eq_mul]
        calc ∑ f, pairMatrix n (α + ε) β γ e f * x.ofLp f
            = ∑ f, (pairMatrix n α β γ e f * x.ofLp f + (if e = f then ε * x.ofLp f else 0)) :=
              Finset.sum_congr rfl fun f _ ↦ by by_cases h : e = f <;> simp [h]; ring
          _ = _ := by rw [Finset.sum_add_distrib]; simp
      rw [hsplit, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
      linarith [hpsd x, mul_pos hε (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hx0))]
    have hlim {v : ℝ} (hv : ∀ ε > 0, 0 < v + ε) : 0 ≤ v := by
      by_contra hlt; push Not at hlt; linarith [hv (-v / 2) (by linarith)]
    refine ⟨hlim fun ε hp ↦ ?_, hlim fun ε hp ↦ ?_, fun hn4 ↦ hlim fun ε hp ↦ ?_⟩
    · have := (hε ε hp).1; rw [eigVal1_def] at this ⊢; linarith
    · have := (hε ε hp).2.1; rw [eigVal2_def] at this ⊢; linarith
    · have := (hε ε hp).2.2 hn4; rw [eigVal3_def] at this ⊢; linarith
  · rintro ⟨h1, h2, h3⟩ x
    obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, rfl⟩ := exists_orthogonal_eigenspace_decomp n x
    rw [inner_pairOp_eq_of_decomp α β γ hx₁ hx₂ hx₃]
    have h3t := mul_sq_nonneg_of_eigVal3 hn h3 hx₃
    nlinarith [sq_nonneg ‖x₁‖, sq_nonneg ‖x₂‖]

private lemma innerDetProd_ne_zero_of_eigVal_ne_zero {n : ℕ} (hn : 3 ≤ n) {α β γ : ℝ}
    (h1 : eigVal1 n α β γ ≠ 0) (h2 : eigVal2 n α β γ ≠ 0)
    (h3 : 4 ≤ n → eigVal3 α β γ ≠ 0) : innerDetProd n α β γ ≠ 0 := by
  rw [innerDetProd_def]; refine mul_ne_zero (mul_ne_zero h1 (pow_ne_zero _ h2)) ?_
  obtain rfl | hn4 := eq_or_lt_of_le hn <;> [norm_num; exact pow_ne_zero _ (h3 hn4)]

/-- Invertible linear equivalence induced by `pairOp n α β γ` when its eigenvalues are nonzero. -/
noncomputable def pairOpEquiv {n : ℕ} (hn : 3 ≤ n) (α β γ : ℝ)
    (h1 : eigVal1 n α β γ ≠ 0) (h2 : eigVal2 n α β γ ≠ 0)
    (h3 : 4 ≤ n → eigVal3 α β γ ≠ 0) : PairSpace n ≃ₗ[ℝ] PairSpace n :=
  (pairOp n α β γ).equivOfDetNeZero
    (by rw [pairOp_det hn]; exact innerDetProd_ne_zero_of_eigVal_ne_zero hn h1 h2 h3)
@[simp]
theorem pairOpEquiv_apply {n : ℕ} (hn : 3 ≤ n) (α β γ : ℝ) (h1 : eigVal1 n α β γ ≠ 0)
    (h2 : eigVal2 n α β γ ≠ 0) (h3 : 4 ≤ n → eigVal3 α β γ ≠ 0) (x : PairSpace n) :
    pairOpEquiv hn α β γ h1 h2 h3 x = pairOp n α β γ x := by rfl

theorem pairOpEquiv_symm_of_decomp {n : ℕ} (hn : 3 ≤ n) (α β γ : ℝ) (h1 : eigVal1 n α β γ ≠ 0)
    (h2 : eigVal2 n α β γ ≠ 0) (h3 : 4 ≤ n → eigVal3 α β γ ≠ 0) {x₁ x₂ x₃ : PairSpace n}
    (hx₁ : x₁ ∈ eigenspaceV1 n) (hx₂ : x₂ ∈ eigenspaceV2 n) (hx₃ : x₃ ∈ eigenspaceV3 n) :
    (pairOpEquiv hn α β γ h1 h2 h3).symm (x₁ + x₂ + x₃) =
      (eigVal1 n α β γ)⁻¹ • x₁ + (eigVal2 n α β γ)⁻¹ • x₂ + (eigVal3 α β γ)⁻¹ • x₃ := by
  refine (pairOpEquiv hn α β γ h1 h2 h3).injective ?_
  rw [(pairOpEquiv hn α β γ h1 h2 h3).apply_symm_apply, pairOpEquiv_apply, map_add, map_add,
    map_smul, map_smul, map_smul, pairOp_eq_smul_of_mem_eigenspaceV1 α β γ hx₁,
    pairOp_eq_smul_of_mem_eigenspaceV2 α β γ hx₂, pairOp_eq_smul_of_mem_eigenspaceV3 α β γ hx₃,
    smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ h1, inv_mul_cancel₀ h2, one_smul, one_smul]
  obtain rfl | hn4 := eq_or_lt_of_le hn
  · rw [eigenspaceV3_three_eq_bot, Submodule.mem_bot] at hx₃; simp [hx₃]
  · rw [inv_mul_cancel₀ (h3 hn4), one_smul]

theorem norm_sq_pairOpEquiv_symm_eq {n : ℕ} (hn : 3 ≤ n) (α β γ : ℝ) (h1 : eigVal1 n α β γ ≠ 0)
    (h2 : eigVal2 n α β γ ≠ 0) (h3 : 4 ≤ n → eigVal3 α β γ ≠ 0) {x₁ x₂ x₃ : PairSpace n}
    (hx₁ : x₁ ∈ eigenspaceV1 n) (hx₂ : x₂ ∈ eigenspaceV2 n) (hx₃ : x₃ ∈ eigenspaceV3 n) :
    ‖(pairOpEquiv hn α β γ h1 h2 h3).symm (x₁ + x₂ + x₃)‖ ^ 2 =
      (eigVal1 n α β γ)⁻¹ ^ 2 * ‖x₁‖ ^ 2 + (eigVal2 n α β γ)⁻¹ ^ 2 * ‖x₂‖ ^ 2 +
        (eigVal3 α β γ)⁻¹ ^ 2 * ‖x₃‖ ^ 2 := by
  rw [pairOpEquiv_symm_of_decomp hn α β γ h1 h2 h3 hx₁ hx₂ hx₃, norm_sq_eq_of_decomp
    (Submodule.smul_mem _ _ hx₁) (Submodule.smul_mem _ _ hx₂) (Submodule.smul_mem _ _ hx₃)]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

theorem norm_pairOpEquiv_symm_le {n : ℕ} (hn : 3 ≤ n) (α β γ m : ℝ) (hm : 0 < m)
    (hm1 : m ≤ eigVal1 n α β γ) (hm2 : m ≤ eigVal2 n α β γ) (hm3 : 4 ≤ n → m ≤ eigVal3 α β γ)
    (v : PairSpace n) :
    ‖(pairOpEquiv hn α β γ (by linarith) (by linarith)
      (fun hn4 ↦ by linarith [hm3 hn4])).symm v‖ ≤ m⁻¹ * ‖v‖ := by
  obtain ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, rfl⟩ := exists_orthogonal_eigenspace_decomp n v
  have h1 : eigVal1 n α β γ ≠ 0 := by linarith
  have h2 : eigVal2 n α β γ ≠ 0 := by linarith
  have h3 : 4 ≤ n → eigVal3 α β γ ≠ 0 := fun hn4 ↦ by linarith [hm3 hn4]
  have hsq :
      ‖(pairOpEquiv hn α β γ h1 h2 h3).symm (v₁ + v₂ + v₃)‖ ^ 2 ≤ (m⁻¹ * ‖v₁ + v₂ + v₃‖) ^ 2 := by
    rw [norm_sq_pairOpEquiv_symm_eq hn α β γ h1 h2 h3 hv₁ hv₂ hv₃, mul_pow,
      norm_sq_eq_of_decomp hv₁ hv₂ hv₃]
    have hinv1 := pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) (inv_anti₀ hm hm1) 2
    have hinv2 := pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) (inv_anti₀ hm hm2) 2
    have hterm3 : (eigVal3 α β γ)⁻¹ ^ 2 * ‖v₃‖ ^ 2 ≤ m⁻¹ ^ 2 * ‖v₃‖ ^ 2 := by
      obtain rfl | hn4 := eq_or_lt_of_le hn
      · rw [eigenspaceV3_three_eq_bot, Submodule.mem_bot] at hv₃; simp [hv₃]
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
          (inv_nonneg.2 (by linarith [hm3 hn4])) (inv_anti₀ hm (hm3 hn4)) 2) (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right hinv1 (sq_nonneg ‖v₁‖),
      mul_le_mul_of_nonneg_right hinv2 (sq_nonneg ‖v₂‖)]
  have hnonneg : 0 ≤ m⁻¹ * ‖v₁ + v₂ + v₃‖ := mul_nonneg (inv_nonneg.2 hm.le) (norm_nonneg _)
  nlinarith [norm_nonneg ((pairOpEquiv hn α β γ h1 h2 h3).symm (v₁ + v₂ + v₃))]

theorem isEllipsoid_pairEllipsoid {n : ℕ} (hn : 3 ≤ n) (α β γ δ : ℝ)
    (h1 : eigVal1 n α β γ ≠ 0) (h2 : eigVal2 n α β γ ≠ 0)
    (h3 : 4 ≤ n → eigVal3 α β γ ≠ 0) : IsEllipsoid (pairEllipsoid n α β γ δ) := by
  rw [isEllipsoid_iff_exists_linearEquiv_add]
  exact ⟨pairOpEquiv hn α β γ h1 h2 h3, constVec n δ, by simp [pairEllipsoid_def]⟩

theorem volumeReal_pairEllipsoid {n : ℕ} (hn : 3 ≤ n) {α β γ δ : ℝ}
    (h1 : 0 < eigVal1 n α β γ) (h2 : 0 < eigVal2 n α β γ)
    (h3 : 4 ≤ n → 0 < eigVal3 α β γ) : volume.real (pairEllipsoid n α β γ δ) =
      innerDetProd n α β γ * volume.real (closedBall (0 : PairSpace n) 1) := by
  let T := pairOpEquiv hn α β γ h1.ne' h2.ne' (fun hn4 ↦ (h3 hn4).ne')
  have heq : pairEllipsoid n α β γ δ = constVec n δ +ᵥ (T '' closedBall (0 : PairSpace n) 1) := by
    rw [pairEllipsoid_def]; ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add, T,
      pairOpEquiv_apply]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨pairOp n α β γ x, ⟨x, hx, rfl⟩, by rw [← hxy, add_comm]⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, by rw [← hxy, add_comm]⟩⟩
  rw [heq, measureReal_def, measure_vadd]
  change (volume ((T : PairSpace n →ₗ[ℝ] PairSpace n) '' closedBall (0 : PairSpace n) 1)).toReal = _
  rw [volume.addHaar_image_linearMap (T : PairSpace n →ₗ[ℝ] PairSpace n),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def]
  have hdet_pos : 0 < innerDetProd n α β γ := by
    rw [innerDetProd_def]; refine mul_pos (mul_pos h1 (pow_pos h2 _)) ?_
    obtain rfl | hn4 := eq_or_lt_of_le hn <;> [norm_num; exact pow_pos (h3 hn4) _]
  rw [show (T : PairSpace n →ₗ[ℝ] PairSpace n).det = innerDetProd n α β γ from pairOp_det hn α β γ,
    abs_of_pos hdet_pos]

end Eigenspaces

end Papers.arxiv_2305_02113
