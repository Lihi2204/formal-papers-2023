module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumana Hatui, "On Projective
   representations of direct product of groups", arXiv:2311.11049,
   https://arxiv.org/abs/2311.11049. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11049.RestrictionIndexP

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Matrix Extension Rank and Kernel Counts over `ZMod p` (`arXiv:2311.11049`, §4)

This module develops the prime-field matrix extension rank and kernel-non-containment counting
machinery used in the index-`p²` projective restriction theorems of Sumana Hatui, *On Projective
representations of direct product of groups* (`arXiv:2311.11049`, Section 4). All results are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2311_11049.stackTwoRows`,
  `Papers.arxiv_2311_11049.rank_stackTwoRows`,
  `Papers.arxiv_2311_11049.natCard_stackTwoRows_rank_eq`,
  `Papers.arxiv_2311_11049.natCard_stackTwoRows_rank_add_one`,
  `Papers.arxiv_2311_11049.natCard_stackTwoRows_rank_add_two`.
* `Papers.arxiv_2311_11049.twoRowComplementEquiv`,
  `Papers.arxiv_2311_11049.natCard_matrix_twoRow_ext_rank_eq`,
  `Papers.arxiv_2311_11049.natCard_matrix_twoRow_ext_rank_add_one`,
  `Papers.arxiv_2311_11049.natCard_matrix_twoRow_ext_rank_add_two`,
  `Papers.arxiv_2311_11049.natCard_matrix_twoRow_rank_eq`,
  `Papers.arxiv_2311_11049.natCard_matrix_twoRow_rank_add_one`,
  `Papers.arxiv_2311_11049.natCard_matrix_twoRow_rank_add_two`,
  `Papers.arxiv_2311_11049.natCard_matrix_twoCol_ext_rank_eq`,
  `Papers.arxiv_2311_11049.natCard_matrix_twoCol_ext_rank_add_one`,
  `Papers.arxiv_2311_11049.natCard_matrix_twoCol_ext_rank_add_two`,
  `Papers.arxiv_2311_11049.natCard_matrix_twoCol_rank_eq`,
  `Papers.arxiv_2311_11049.natCard_matrix_twoCol_rank_add_one`,
  `Papers.arxiv_2311_11049.natCard_matrix_twoCol_rank_add_two`,
  `Papers.arxiv_2311_11049.exists_transpose_mulVec_eq_zero_ne_of_twoRow_rank_add_one`,
  `Papers.arxiv_2311_11049.exists_mulVec_eq_zero_ne_of_twoCol_rank_add_one`.
* `Papers.arxiv_2311_11049.extMat`,
  `Papers.arxiv_2311_11049.dotProduct_eq_of_transpose_mulVec_eq`,
  `Papers.arxiv_2311_11049.extMat_rank_ker_of_mem_rowSpan_mem_colSpan`,
  `Papers.arxiv_2311_11049.extMat_rank_ker_of_mem_rowSpan_not_colSpan`,
  `Papers.arxiv_2311_11049.extMat_rank_ker_of_not_rowSpan_mem_colSpan`,
  `Papers.arxiv_2311_11049.extMat_rank_of_not_rowSpan_not_colSpan`,
  `Papers.arxiv_2311_11049.skipComplementEquiv`,
  `Papers.arxiv_2311_11049.natCard_matrix_skipRowCol_rank_eq`,
  `Papers.arxiv_2311_11049.natCard_matrix_skipRowCol_rank_add_one_ker_zero`,
  `Papers.arxiv_2311_11049.natCard_matrix_skipRowCol_rank_add_one_ker_ne`,
  `Papers.arxiv_2311_11049.natCard_matrix_skipRowCol_rank_add_two`.

## Source correspondence

* `Proj_Abelian.tex` (`arXiv:2311.11049`):
  - Section 4 (`lines 1090–1167`): two-row matrix extension rank counts and kernel arguments.
  - Section 4 (`lines 1205–1229`): one-row and one-column extension rank counts (Form `(C)`).

## Formalization Notes

None in the matrix rank counts of this module (for Form `(C)`,
`natCard_matrix_skipRowCol_rank_add_one_ker_zero` and
`natCard_matrix_skipRowCol_rank_add_one_ker_ne` separate the two rank-`(n + 1)` branches).
-/

public section

namespace Papers.arxiv_2311_11049

open scoped Matrix

private theorem finrank_span_singleton_sup_eq_add_one {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Module.Finite F V] {v : V} {W : Submodule F V} (hv : v ∉ W) :
    Module.finrank F ↥((F ∙ v) ⊔ W) = Module.finrank F W + 1 := by
  have hne0 : v ≠ 0 := fun h0 ↦ hv (h0.symm ▸ W.zero_mem)
  have hinf : (F ∙ v) ⊓ W = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨hx1, hx2⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx1
    by_cases hc : c = 0
    · simp [hc]
    · exfalso; exact hv (by simpa [hc] using W.smul_mem c⁻¹ hx2)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ v) W
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hne0] at hmod; omega

private theorem natCard_zmod_eq_pow_finrank (p : ℕ) [Fact p.Prime] (V : Type*) [AddCommGroup V]
    [Module (ZMod p) V] [Module.Finite (ZMod p) V] :
    Nat.card V = p ^ Module.finrank (ZMod p) V := by
  let b := Module.finBasis (ZMod p) V
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, ZMod.card]

private theorem natCard_submatrix_rank_pred_fiber {M₁ M₂ : Type*} [Finite M₁] [Finite M₂]
    (sub : M₁ → M₂) (rk₂ : M₂ → ℕ) (P : M₁ → Prop) (r c : ℕ)
    (hfib : ∀ B : M₂, rk₂ B = r → Nat.card { C : M₁ // sub C = B ∧ P C } = c) :
    Nat.card { C : M₁ // rk₂ (sub C) = r ∧ P C } = c * Nat.card { B : M₂ // rk₂ B = r } := by
  refine natCard_sigmaFiber_const (fun C ↦ ⟨sub C.1, C.2.1⟩) c fun B ↦ ?_
  let e : { C : { C : M₁ // rk₂ (sub C) = r ∧ P C } // ⟨sub C.1, C.2.1⟩ = B } ≃
      { C : M₁ // sub C = B.1 ∧ P C } :=
    { toFun C := ⟨C.1.1, congrArg Subtype.val C.2, C.1.2.2⟩
      invFun C := ⟨⟨C.1, by rw [C.2.1, B.2], C.2.2⟩, Subtype.ext C.2.1⟩
      left_inv _ := rfl, right_inv _ := rfl }
  rw [Nat.card_congr e, hfib B.1 B.2]

/-! ### 1. Generic Two-Row and Two-Column Matrix Rank Extensions -/

section TwoRowColExtensions

/-- Append two rows `v₁, v₂ : Fin s → F` to a matrix `B : Matrix (Fin m) (Fin s) F`, yielding a
`(Fin m ⊕ Fin 2) × Fin s` block matrix. -/
def stackTwoRows {F : Type*} {m s : ℕ} (B : Matrix (Fin m) (Fin s) F)
    (v₁ v₂ : Fin s → F) : Matrix (Fin m ⊕ Fin 2) (Fin s) F :=
  Matrix.of (Sum.elim B.row fun a : Fin 2 ↦ match a with | ⟨0, _⟩ => v₁ | ⟨_ + 1, _⟩ => v₂)

/-- Definitional unfolding of `stackTwoRows`. -/
theorem stackTwoRows_def {F : Type*} {m s : ℕ} (B : Matrix (Fin m) (Fin s) F)
    (v₁ v₂ : Fin s → F) :
    stackTwoRows B v₁ v₂ =
      Matrix.of (Sum.elim B.row fun a : Fin 2 ↦ match a with | ⟨0, _⟩ => v₁ | ⟨_ + 1, _⟩ => v₂) :=
  by rfl

@[simp] theorem stackTwoRows_apply_inl {F : Type*} {m s : ℕ} (B : Matrix (Fin m) (Fin s) F)
    (v₁ v₂ : Fin s → F) (k : Fin m) (l : Fin s) :
    stackTwoRows B v₁ v₂ (Sum.inl k) l = B k l := by rfl

@[simp] theorem stackTwoRows_apply_inr_zero {F : Type*} {m s : ℕ} (B : Matrix (Fin m) (Fin s) F)
    (v₁ v₂ : Fin s → F) (l : Fin s) : stackTwoRows B v₁ v₂ (Sum.inr 0) l = v₁ l := by rfl

@[simp] theorem stackTwoRows_apply_inr_one {F : Type*} {m s : ℕ} (B : Matrix (Fin m) (Fin s) F)
    (v₁ v₂ : Fin s → F) (l : Fin s) : stackTwoRows B v₁ v₂ (Sum.inr 1) l = v₂ l := by rfl

@[simp] theorem stackTwoRows_submatrix_inl {F : Type*} {m s : ℕ} (B : Matrix (Fin m) (Fin s) F)
    (v₁ v₂ : Fin s → F) : (stackTwoRows B v₁ v₂).submatrix Sum.inl id = B := by ext k l; simp

/-- Rank of `stackTwoRows B v₁ v₂` equals `B.rank` plus the dimension of the span of the images
of `v₁` and `v₂` in `(Fin s → F) ⧸ Submodule.span F (Set.range B.row)`. -/
theorem rank_stackTwoRows {F : Type*} [Field F] {m s : ℕ} (B : Matrix (Fin m) (Fin s) F)
    (v₁ v₂ : Fin s → F) :
    (stackTwoRows B v₁ v₂).rank =
      B.rank + Module.finrank F (Submodule.span F
        ({(Submodule.span F (Set.range B.row)).mkQ v₁,
          (Submodule.span F (Set.range B.row)).mkQ v₂} :
          Set ((Fin s → F) ⧸ Submodule.span F (Set.range B.row)))) := by
  set W : Submodule F (Fin s → F) := Submodule.span F (Set.range B.row)
  set U : Submodule F (Fin s → F) := W ⊔ Submodule.span F ({v₁, v₂} : Set (Fin s → F))
  let q := W.mkQ
  have hq0 (x : Fin s → F) : q x = 0 ↔ x ∈ W := by rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  have hspan : Submodule.span F (Set.range (stackTwoRows B v₁ v₂).row) = U := by
    have hrg : Set.range (stackTwoRows B v₁ v₂).row =
        Set.range B.row ∪ ({v₁, v₂} : Set (Fin s → F)) := by
      ext w; simp only [Set.mem_range, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨x, hx⟩ ↦ ?_, ?_⟩
      · subst hx; rcases x with k | a
        · exact Or.inl ⟨k, by ext; simp⟩
        · fin_cases a <;> [exact Or.inr (Or.inl (by ext; simp));
            exact Or.inr (Or.inr (by ext; simp))]
      · rintro (⟨k, rfl⟩ | rfl | rfl)
        exacts [⟨Sum.inl k, by ext; simp⟩, ⟨Sum.inr 0, by ext; simp⟩, ⟨Sum.inr 1, by ext; simp⟩]
    rw [hrg, Submodule.span_union]
  have hker : LinearMap.ker (q.domRestrict U) ≃ₗ[F] W :=
    { toFun x := ⟨x.1.1, (hq0 x.1.1).mp x.2⟩
      invFun w := ⟨⟨w.1, (le_sup_left : W ≤ U) w.2⟩, (hq0 w.1).mpr w.2⟩
      left_inv _ := rfl, right_inv _ := rfl, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hrg : LinearMap.range (q.domRestrict U) = Submodule.span F ({q v₁, q v₂} : Set _) := by
    ext y; simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨u, hu, rfl⟩; obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.mp hu
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hz
      rw [map_add, (hq0 w).mpr hw, zero_add, map_add, map_smul, map_smul]
      exact Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩
    · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
      exact ⟨a • v₁ + b • v₂,
        (le_sup_right : Submodule.span F {v₁, v₂} ≤ U) (Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩),
        by rw [map_add, map_smul, map_smul]⟩
  have hdim := LinearMap.finrank_range_add_finrank_ker (q.domRestrict U)
  have hU : Module.finrank F U = (stackTwoRows B v₁ v₂).rank := by
    rw [Matrix.rank_eq_finrank_span_row, hspan]
  rw [hrg, hker.finrank_eq, ← Matrix.rank_eq_finrank_span_row B, hU] at hdim
  change Module.finrank F ↥(Submodule.span F {W.mkQ v₁, W.mkQ v₂}) + B.rank =
    (stackTwoRows B v₁ v₂).rank at hdim; omega

private theorem finrank_quotient_span_row {F : Type*} [Field F] {m s : ℕ}
    (B : Matrix (Fin m) (Fin s) F) :
    Module.finrank F ((Fin s → F) ⧸ Submodule.span F (Set.range B.row)) = s - B.rank := by
  have h := Submodule.finrank_quotient_add_finrank (Submodule.span F (Set.range B.row))
  rw [Module.finrank_fin_fun, ← Matrix.rank_eq_finrank_span_row B] at h; omega

private theorem natCard_mkQ_pair_fiber (p : ℕ) [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [Module.Finite (ZMod p) V] (W : Submodule (ZMod p) V)
    (u : (V ⧸ W) × (V ⧸ W)) :
    Nat.card { v : V × V // (W.mkQ v.1, W.mkQ v.2) = u } =
      p ^ (2 * Module.finrank (ZMod p) W) := by
  have hq0 (x : V) : W.mkQ x = 0 ↔ x ∈ W := by rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  obtain ⟨v₁₀, hv₁₀⟩ := Submodule.mkQ_surjective W u.1
  obtain ⟨v₂₀, hv₂₀⟩ := Submodule.mkQ_surjective W u.2
  let e : { v : V × V // (W.mkQ v.1, W.mkQ v.2) = u } ≃ ↥W × ↥W :=
    { toFun v :=
        (⟨v.1.1 - v₁₀, (hq0 _).mp (by
          rw [map_sub, show W.mkQ v.1.1 = u.1 from congrArg Prod.fst v.2, hv₁₀, sub_self])⟩,
         ⟨v.1.2 - v₂₀, (hq0 _).mp (by
          rw [map_sub, show W.mkQ v.1.2 = u.2 from congrArg Prod.snd v.2, hv₂₀, sub_self])⟩)
      invFun w := ⟨(v₁₀ + w.1.1, v₂₀ + w.2.1), Prod.ext
        (by dsimp only; rw [map_add, (hq0 _).mpr w.1.2, add_zero, hv₁₀])
        (by dsimp only; rw [map_add, (hq0 _).mpr w.2.2, add_zero, hv₂₀])⟩
      left_inv v := Subtype.ext (Prod.ext (add_sub_cancel v₁₀ v.1.1) (add_sub_cancel v₂₀ v.1.2))
      right_inv w := Prod.ext (Subtype.ext (add_sub_cancel_left v₁₀ w.1.1))
        (Subtype.ext (add_sub_cancel_left v₂₀ w.2.1)) }
  rw [Nat.card_congr e, Nat.card_prod, natCard_zmod_eq_pow_finrank p ↥W, ← pow_add, two_mul]

private theorem finrank_span_singleton_le_one {F Q : Type*} [Field F] [AddCommGroup Q]
    [Module F Q] (x : Q) : Module.finrank F ↥(F ∙ x) ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; rw [Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le _
  · exact (finrank_span_singleton hx).le

private theorem finrank_span_pair_eq_zero_iff {F Q : Type*} [Field F] [AddCommGroup Q]
    [Module F Q] [Module.Finite F Q] (u₁ u₂ : Q) :
    Module.finrank F (Submodule.span F ({u₁, u₂} : Set Q)) = 0 ↔ u₁ = 0 ∧ u₂ = 0 := by
  rw [Submodule.finrank_eq_zero, Submodule.span_eq_bot]; simp

private theorem finrank_span_pair_eq_one_iff {F Q : Type*} [Field F] [AddCommGroup Q]
    [Module F Q] [Module.Finite F Q] (u₁ u₂ : Q) :
    Module.finrank F (Submodule.span F ({u₁, u₂} : Set Q)) = 1 ↔
      (u₁ = 0 ∧ u₂ ≠ 0) ∨ (u₁ ≠ 0 ∧ ∃ c : F, u₂ = c • u₁) := by
  constructor
  · intro h; by_cases h1 : u₁ = 0
    · left; refine ⟨h1, fun h2 ↦ ?_⟩
      have := (finrank_span_pair_eq_zero_iff (F := F) u₁ u₂).mpr ⟨h1, h2⟩; omega
    · right; refine ⟨h1, ?_⟩
      have hle : F ∙ u₁ ≤ Submodule.span F ({u₁, u₂} : Set Q) :=
        Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert u₁ _))
      have heq := Submodule.eq_of_le_of_finrank_eq hle ((finrank_span_singleton h1).trans h.symm)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        (heq ▸ Submodule.subset_span (Set.mem_insert_of_mem u₁ (Set.mem_singleton u₂)))
      exact ⟨c, hc.symm⟩
  · rintro (⟨rfl, h2⟩ | ⟨h1, c, rfl⟩)
    · rw [Submodule.span_insert_zero, finrank_span_singleton h2]
    · have hsp : Submodule.span F ({u₁, c • u₁} : Set Q) = F ∙ u₁ := by
        apply le_antisymm
        · rw [Submodule.span_le]; rintro x (rfl | rfl)
          exacts [Submodule.mem_span_singleton_self _,
            Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)]
        · exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert u₁ _))
      rw [hsp, finrank_span_singleton h1]

private theorem finrank_span_pair_eq_two_iff {F Q : Type*} [Field F] [AddCommGroup Q]
    [Module F Q] [Module.Finite F Q] (u₁ u₂ : Q) :
    Module.finrank F (Submodule.span F ({u₁, u₂} : Set Q)) = 2 ↔ u₁ ≠ 0 ∧ u₂ ∉ F ∙ u₁ := by
  constructor
  · intro h; refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · have := finrank_span_singleton_le_one (F := F) u₂
      rw [h1, Submodule.span_insert_zero] at h; omega
    · have hsp : Submodule.span F ({u₁, u₂} : Set Q) = F ∙ u₁ := by
        apply le_antisymm
        · rw [Submodule.span_le]; rintro x (rfl | rfl)
          exacts [Submodule.mem_span_singleton_self _, h2]
        · exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert u₁ _))
      have := finrank_span_singleton_le_one (F := F) u₁; rw [hsp] at h; omega
  · rintro ⟨h1, h2⟩
    have hsp : Submodule.span F ({u₁, u₂} : Set Q) = (F ∙ u₂) ⊔ (F ∙ u₁) := by
      rw [← Set.singleton_union, Submodule.span_union, sup_comm]
    rw [hsp, finrank_span_singleton_sup_eq_add_one h2, finrank_span_singleton h1]

private theorem natCard_pair_finrank_span (p : ℕ) [Fact p.Prime] {Q : Type*} [AddCommGroup Q]
    [Module (ZMod p) Q] [Module.Finite (ZMod p) Q] :
    Nat.card { u : Q × Q // Module.finrank (ZMod p) (Submodule.span (ZMod p) {u.1, u.2}) = 0 } = 1
    ∧ Nat.card { u : Q × Q // Module.finrank (ZMod p) (Submodule.span (ZMod p) {u.1, u.2}) = 1 } =
      (p + 1) * (p ^ Module.finrank (ZMod p) Q - 1)
    ∧ Nat.card { u : Q × Q // Module.finrank (ZMod p) (Submodule.span (ZMod p) {u.1, u.2}) = 2 } =
      (p ^ Module.finrank (ZMod p) Q - 1) * (p ^ Module.finrank (ZMod p) Q - p) := by
  classical
  have _ : Finite Q := Finite.of_equiv _ (Module.finBasis (ZMod p) Q).equivFun.toEquiv.symm
  let _ := Fintype.ofFinite Q
  have hne0 : Nat.card { u : Q // u ≠ 0 } = p ^ Module.finrank (ZMod p) Q - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun u : Q ↦ u = 0),
      Fintype.card_subtype_eq (0 : Q), ← Nat.card_eq_fintype_card, natCard_zmod_eq_pow_finrank p Q]
  refine ⟨?_, ?_, ?_⟩
  · let e : { u : Q × Q // Module.finrank (ZMod p) (Submodule.span (ZMod p) {u.1, u.2}) = 0 } ≃
        Unit :=
      { toFun _ := ()
        invFun _ := ⟨(0, 0),
          (finrank_span_pair_eq_zero_iff (F := ZMod p) (0 : Q) 0).mpr ⟨rfl, rfl⟩⟩
        left_inv u := by
          obtain ⟨⟨a, b⟩, h⟩ := u
          obtain ⟨rfl, rfl⟩ := (finrank_span_pair_eq_zero_iff (F := ZMod p) a b).mp h; rfl
        right_inv _ := rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_unit]
  · let P₁ : Q × Q → Prop := fun u ↦ u.1 = 0 ∧ u.2 ≠ 0
    let P₂ : Q × Q → Prop := fun u ↦ u.1 ≠ 0 ∧ ∃ c : ZMod p, u.2 = c • u.1
    let heq : { u : Q × Q // Module.finrank (ZMod p) (Submodule.span (ZMod p) {u.1, u.2}) = 1 } ≃
        { u : Q × Q // P₁ u ∨ P₂ u } :=
      { toFun u := ⟨u.1, (finrank_span_pair_eq_one_iff u.1.1 u.1.2).mp u.2⟩
        invFun u := ⟨u.1, (finrank_span_pair_eq_one_iff u.1.1 u.1.2).mpr u.2⟩
        left_inv _ := rfl, right_inv _ := rfl }
    let e₁ : { u : Q × Q // P₁ u } ≃ { u₂ : Q // u₂ ≠ 0 } :=
      { toFun u := ⟨u.1.2, u.2.2⟩, invFun u₂ := ⟨(0, u₂.1), rfl, u₂.2⟩
        left_inv u := Subtype.ext (Prod.ext u.2.1.symm rfl), right_inv _ := rfl }
    let g₂ : ({ u₁ : Q // u₁ ≠ 0 } × ZMod p) → { u : Q × Q // P₂ u } :=
      fun x ↦ ⟨(x.1.1, x.2 • x.1.1), x.1.2, x.2, rfl⟩
    have hg₂ : Function.Bijective g₂ := by
      refine ⟨fun x y hxy ↦ ?_, fun ⟨⟨u₁, u₂⟩, h1, c, hc⟩ ↦
        ⟨(⟨u₁, h1⟩, c), Subtype.ext (Prod.ext rfl hc.symm)⟩⟩
      have h1 : x.1 = y.1 := Subtype.ext (congrArg (fun z ↦ z.1.1) hxy)
      have h2 : x.2 • x.1.1 = y.2 • y.1.1 := congrArg (fun z ↦ z.1.2) hxy
      rw [h1] at h2
      exact Prod.ext h1 (sub_eq_zero.mp
        ((smul_eq_zero.mp (by rw [sub_smul, h2, sub_self])).resolve_right y.1.2))
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card,
      Fintype.card_subtype_or_disjoint P₁ P₂ (fun _ ha hb u hu ↦ absurd (ha u hu).1 (hb u hu).1),
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_congr e₁,
      ← Nat.card_congr (Equiv.ofBijective g₂ hg₂), Nat.card_prod, hne0,
      Nat.card_eq_fintype_card, ZMod.card]; ring
  · let S := { u : Q × Q // u.1 ≠ 0 ∧ u.2 ∉ ZMod p ∙ u.1 }
    let heq : { u : Q × Q // Module.finrank (ZMod p) (Submodule.span (ZMod p) {u.1, u.2}) = 2 } ≃
        S :=
      { toFun u := ⟨u.1, (finrank_span_pair_eq_two_iff u.1.1 u.1.2).mp u.2⟩
        invFun u := ⟨u.1, (finrank_span_pair_eq_two_iff u.1.1 u.1.2).mpr u.2⟩
        left_inv _ := rfl, right_inv _ := rfl }
    let es : S ≃ Σ u₁ : { u₁ : Q // u₁ ≠ 0 }, { u₂ : Q // u₂ ∉ ZMod p ∙ u₁.1 } :=
      { toFun u := ⟨⟨u.1.1, u.2.1⟩, ⟨u.1.2, u.2.2⟩⟩, invFun u := ⟨(u.1.1, u.2.1), u.1.2, u.2.2⟩
        left_inv _ := rfl, right_inv _ := rfl }
    have hfib (u₁ : { u₁ : Q // u₁ ≠ 0 }) :
        Nat.card { u₂ : Q // u₂ ∉ ZMod p ∙ u₁.1 } = p ^ Module.finrank (ZMod p) Q - p := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun u₂ : Q ↦ u₂ ∈ ZMod p ∙ u₁.1),
        ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, natCard_zmod_eq_pow_finrank p Q,
        natCard_zmod_eq_pow_finrank p ↥(ZMod p ∙ u₁.1), finrank_span_singleton u₁.2, pow_one]
    rw [Nat.card_congr heq, Nat.card_congr es, Nat.card_sigma]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      hne0]

private theorem natCard_stackTwoRows_rank_add (p : ℕ) [Fact p.Prime] {m s : ℕ}
    (B : Matrix (Fin m) (Fin s) (ZMod p)) (k : ℕ) :
    Nat.card { v : (Fin s → ZMod p) × (Fin s → ZMod p) //
        (stackTwoRows B v.1 v.2).rank = B.rank + k } =
      p ^ (2 * B.rank) *
        Nat.card { u : ((Fin s → ZMod p) ⧸ Submodule.span (ZMod p) (Set.range B.row)) ×
            ((Fin s → ZMod p) ⧸ Submodule.span (ZMod p) (Set.range B.row)) //
          Module.finrank (ZMod p) (Submodule.span (ZMod p) {u.1, u.2}) = k } := by
  let W := Submodule.span (ZMod p) (Set.range B.row)
  let Q := (Fin s → ZMod p) ⧸ W
  have _ : Finite Q := Finite.of_equiv _ (Module.finBasis (ZMod p) Q).equivFun.toEquiv.symm
  let hrk : { v : (Fin s → ZMod p) × (Fin s → ZMod p) //
        (stackTwoRows B v.1 v.2).rank = B.rank + k } ≃
      { v : (Fin s → ZMod p) × (Fin s → ZMod p) //
        Module.finrank (ZMod p) (Submodule.span (ZMod p) {W.mkQ v.1, W.mkQ v.2}) = k } :=
    { toFun v := ⟨v.1, by have h := v.2; rw [rank_stackTwoRows] at h; exact Nat.add_left_cancel h⟩
      invFun v := ⟨v.1, by rw [rank_stackTwoRows, v.2]⟩, left_inv _ := rfl, right_inv _ := rfl }
  rw [Nat.card_congr hrk]
  refine natCard_sigmaFiber_const (fun v ↦ ⟨(W.mkQ v.1.1, W.mkQ v.1.2), v.2⟩)
    (p ^ (2 * B.rank)) fun u ↦ ?_
  let ef :
      { v : { v : (Fin s → ZMod p) × (Fin s → ZMod p) //
          Module.finrank (ZMod p) (Submodule.span (ZMod p) {W.mkQ v.1, W.mkQ v.2}) = k } //
        (⟨(W.mkQ v.1.1, W.mkQ v.1.2), v.2⟩ :
          { u : Q × Q // Module.finrank (ZMod p) (Submodule.span (ZMod p) {u.1, u.2}) = k }) = u } ≃
        { v : (Fin s → ZMod p) × (Fin s → ZMod p) // (W.mkQ v.1, W.mkQ v.2) = u.1 } :=
    { toFun v := ⟨v.1.1, congrArg Subtype.val v.2⟩
      invFun v := ⟨⟨v.1, by
        rw [show W.mkQ v.1.1 = u.1.1 from congrArg Prod.fst v.2,
          show W.mkQ v.1.2 = u.1.2 from congrArg Prod.snd v.2]; exact u.2⟩, Subtype.ext v.2⟩
      left_inv _ := rfl, right_inv _ := rfl }
  rw [Nat.card_congr ef, natCard_mkQ_pair_fiber p W u.1, ← Matrix.rank_eq_finrank_span_row B]

/-- Number of row-pairs `(v₁, v₂)` whose extension `stackTwoRows B v₁ v₂` preserves rank
`B.rank`: `p ^ (2 * B.rank)`. -/
theorem natCard_stackTwoRows_rank_eq (p : ℕ) [Fact p.Prime] {m s : ℕ}
    (B : Matrix (Fin m) (Fin s) (ZMod p)) :
    Nat.card { v : (Fin s → ZMod p) × (Fin s → ZMod p) //
        (stackTwoRows B v.1 v.2).rank = B.rank } = p ^ (2 * B.rank) := by
  have h := natCard_stackTwoRows_rank_add p B 0
  rw [add_zero, (natCard_pair_finrank_span p).1, mul_one] at h; exact h

/-- Number of row-pairs `(v₁, v₂)` whose extension `stackTwoRows B v₁ v₂` increases rank by `1`:
`p ^ (2 * B.rank) * (p + 1) * (p ^ (s - B.rank) - 1)`. -/
theorem natCard_stackTwoRows_rank_add_one (p : ℕ) [Fact p.Prime] {m s : ℕ}
    (B : Matrix (Fin m) (Fin s) (ZMod p)) :
    Nat.card { v : (Fin s → ZMod p) × (Fin s → ZMod p) //
        (stackTwoRows B v.1 v.2).rank = B.rank + 1 } =
      p ^ (2 * B.rank) * (p + 1) * (p ^ (s - B.rank) - 1) := by
  rw [natCard_stackTwoRows_rank_add p B 1, (natCard_pair_finrank_span p).2.1,
    finrank_quotient_span_row B, mul_assoc]

/-- Number of row-pairs `(v₁, v₂)` whose extension `stackTwoRows B v₁ v₂` increases rank by `2`:
`p ^ (2 * B.rank) * (p ^ (s - B.rank) - 1) * (p ^ (s - B.rank) - p)`. -/
theorem natCard_stackTwoRows_rank_add_two (p : ℕ) [Fact p.Prime] {m s : ℕ}
    (B : Matrix (Fin m) (Fin s) (ZMod p)) :
    Nat.card { v : (Fin s → ZMod p) × (Fin s → ZMod p) //
        (stackTwoRows B v.1 v.2).rank = B.rank + 2 } =
      p ^ (2 * B.rank) * (p ^ (s - B.rank) - 1) * (p ^ (s - B.rank) - p) := by
  rw [natCard_stackTwoRows_rank_add p B 2, (natCard_pair_finrank_span p).2.2,
    finrank_quotient_span_row B, mul_assoc]

/-- Equivalence `Fin (t - 2) ⊕ Fin 2 ≃ Fin t` pairing any embedding `f : Fin (t - 2) ↪ Fin t`
with two distinct omitted indices `i ≠ j` (when `2 ≤ t`). -/
noncomputable def twoRowComplementEquiv {t : ℕ} (ht : 2 ≤ t) (f : Fin (t - 2) ↪ Fin t)
    {i j : Fin t} (hij : i ≠ j) (hfi : ∀ k, f k ≠ i) (hfj : ∀ k, f k ≠ j) :
    Fin (t - 2) ⊕ Fin 2 ≃ Fin t :=
  let toFun : Fin (t - 2) ⊕ Fin 2 → Fin t := Sum.elim f fun a ↦ match a with
    | ⟨0, _⟩ => i
    | ⟨_ + 1, _⟩ => j
  have hinj : Function.Injective toFun := by
    intro x y hxy; rcases x with k₁ | a₁ <;> rcases y with k₂ | a₂
    · exact congrArg Sum.inl (f.injective hxy)
    · fin_cases a₂ <;> [exact absurd hxy (hfi k₁); exact absurd hxy (hfj k₁)]
    · fin_cases a₁ <;> [exact absurd hxy.symm (hfi k₂); exact absurd hxy.symm (hfj k₂)]
    · fin_cases a₁ <;> fin_cases a₂ <;>
        first | rfl | exact absurd hxy hij | exact absurd hxy.symm hij
  Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).mpr
    ⟨hinj, by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩)

@[simp] theorem twoRowComplementEquiv_inl {t : ℕ} (ht : 2 ≤ t) (f : Fin (t - 2) ↪ Fin t)
    {i j : Fin t} (hij : i ≠ j) (hfi : ∀ k, f k ≠ i) (hfj : ∀ k, f k ≠ j) (k : Fin (t - 2)) :
    twoRowComplementEquiv ht f hij hfi hfj (Sum.inl k) = f k := by rfl

@[simp] theorem twoRowComplementEquiv_inr_zero {t : ℕ} (ht : 2 ≤ t) (f : Fin (t - 2) ↪ Fin t)
    {i j : Fin t} (hij : i ≠ j) (hfi : ∀ k, f k ≠ i) (hfj : ∀ k, f k ≠ j) :
    twoRowComplementEquiv ht f hij hfi hfj (Sum.inr 0) = i := by rfl

@[simp] theorem twoRowComplementEquiv_inr_one {t : ℕ} (ht : 2 ≤ t) (f : Fin (t - 2) ↪ Fin t)
    {i j : Fin t} (hij : i ≠ j) (hfi : ∀ k, f k ≠ i) (hfj : ∀ k, f k ≠ j) :
    twoRowComplementEquiv ht f hij hfi hfj (Sum.inr 1) = j := by rfl

private noncomputable def twoRowFiberEquiv {F : Type*} [Field F] {t s : ℕ} (ht : 2 ≤ t)
    (f : Fin (t - 2) ↪ Fin t) {i j : Fin t} (hij : i ≠ j) (hfi : ∀ k, f k ≠ i)
    (hfj : ∀ k, f k ≠ j) (B : Matrix (Fin (t - 2)) (Fin s) F) (r : ℕ) :
    { C : Matrix (Fin t) (Fin s) F // C.submatrix f id = B ∧ C.rank = r } ≃
      { v : (Fin s → F) × (Fin s → F) // (stackTwoRows B v.1 v.2).rank = r } :=
  let e := twoRowComplementEquiv ht f hij hfi hfj
  { toFun C := ⟨(C.1.row i, C.1.row j), by
      have hsub : stackTwoRows B (C.1.row i) (C.1.row j) = C.1.submatrix e id := by
        ext x l; rcases x with k' | a
        · simpa [e] using (congrFun (congrFun C.2.1 k') l).symm
        · fin_cases a <;> simp [e]
      rw [hsub]; change (C.1.submatrix e (Equiv.refl (Fin s))).rank = r
      rw [Matrix.rank_submatrix C.1 e (Equiv.refl (Fin s)), C.2.2]⟩
    invFun v := ⟨(stackTwoRows B v.1.1 v.1.2).submatrix e.symm id, by
      have hsub : ((stackTwoRows B v.1.1 v.1.2).submatrix e.symm id).submatrix f id = B := by
        ext k' l; have hfk : e.symm (f k') = Sum.inl k' := e.injective (by simp [e]); simp [hfk]
      refine ⟨hsub, ?_⟩
      change ((stackTwoRows B v.1.1 v.1.2).submatrix e.symm (Equiv.refl (Fin s))).rank = r
      rw [Matrix.rank_submatrix (stackTwoRows B v.1.1 v.1.2) e.symm (Equiv.refl (Fin s)), v.2]⟩
    left_inv C := by
      apply Subtype.ext; ext x l; dsimp only; obtain ⟨y, rfl⟩ := e.surjective x
      rw [Matrix.submatrix_apply, e.symm_apply_apply, id_eq]
      rcases y with k' | a
      · simpa [e] using (congrFun (congrFun C.2.1 k') l).symm
      · fin_cases a <;> simp [e]
    right_inv v := by
      apply Subtype.ext
      have hi : e.symm i = Sum.inr 0 := e.injective (by simp [e])
      have hj : e.symm j = Sum.inr 1 := e.injective (by simp [e])
      ext <;> simp [hi, hj] }

/-- Number of `t × s` matrices over `ZMod p` restricting along `f` to `B` and having rank
`B.rank`: `p ^ (2 * B.rank)`. -/
theorem natCard_matrix_twoRow_ext_rank_eq (p : ℕ) [Fact p.Prime] {t s : ℕ} (ht : 2 ≤ t)
    (f : Fin (t - 2) ↪ Fin t) {i j : Fin t} (hij : i ≠ j) (hfi : ∀ k, f k ≠ i)
    (hfj : ∀ k, f k ≠ j) (B : Matrix (Fin (t - 2)) (Fin s) (ZMod p)) :
    Nat.card { C : Matrix (Fin t) (Fin s) (ZMod p) // C.submatrix f id = B ∧ C.rank = B.rank } =
      p ^ (2 * B.rank) := by
  rw [Nat.card_congr (twoRowFiberEquiv ht f hij hfi hfj B B.rank)]
  exact natCard_stackTwoRows_rank_eq p B

/-- Number of `t × s` matrices over `ZMod p` restricting along `f` to `B` and having rank
`B.rank + 1`: `p ^ (2 * B.rank) * (p + 1) * (p ^ (s - B.rank) - 1)`. -/
theorem natCard_matrix_twoRow_ext_rank_add_one (p : ℕ) [Fact p.Prime] {t s : ℕ} (ht : 2 ≤ t)
    (f : Fin (t - 2) ↪ Fin t) {i j : Fin t} (hij : i ≠ j) (hfi : ∀ k, f k ≠ i)
    (hfj : ∀ k, f k ≠ j) (B : Matrix (Fin (t - 2)) (Fin s) (ZMod p)) :
    Nat.card { C : Matrix (Fin t) (Fin s) (ZMod p) //
        C.submatrix f id = B ∧ C.rank = B.rank + 1 } =
      p ^ (2 * B.rank) * (p + 1) * (p ^ (s - B.rank) - 1) := by
  rw [Nat.card_congr (twoRowFiberEquiv ht f hij hfi hfj B (B.rank + 1))]
  exact natCard_stackTwoRows_rank_add_one p B

/-- Number of `t × s` matrices over `ZMod p` restricting along `f` to `B` and having rank
`B.rank + 2`: `p ^ (2 * B.rank) * (p ^ (s - B.rank) - 1) * (p ^ (s - B.rank) - p)`. -/
theorem natCard_matrix_twoRow_ext_rank_add_two (p : ℕ) [Fact p.Prime] {t s : ℕ} (ht : 2 ≤ t)
    (f : Fin (t - 2) ↪ Fin t) {i j : Fin t} (hij : i ≠ j) (hfi : ∀ k, f k ≠ i)
    (hfj : ∀ k, f k ≠ j) (B : Matrix (Fin (t - 2)) (Fin s) (ZMod p)) :
    Nat.card { C : Matrix (Fin t) (Fin s) (ZMod p) //
        C.submatrix f id = B ∧ C.rank = B.rank + 2 } =
      p ^ (2 * B.rank) * (p ^ (s - B.rank) - 1) * (p ^ (s - B.rank) - p) := by
  rw [Nat.card_congr (twoRowFiberEquiv ht f hij hfi hfj B (B.rank + 2))]
  exact natCard_stackTwoRows_rank_add_two p B

/-- Count of `t × s` matrices over `ZMod p` whose `f`-row-submatrix has rank `n` and whose total
rank is `n` (when `n ≤ t - 2`): `p ^ (2 * n) * Z p (t - 2) s n`. -/
theorem natCard_matrix_twoRow_rank_eq (p : ℕ) [Fact p.Prime] {t s : ℕ} (ht : 2 ≤ t)
    (f : Fin (t - 2) ↪ Fin t) {i j : Fin t} (hij : i ≠ j) (hfi : ∀ k, f k ≠ i)
    (hfj : ∀ k, f k ≠ j) (n : ℕ) (hn : n ≤ t - 2) :
    Nat.card { C : Matrix (Fin t) (Fin s) (ZMod p) //
        (C.submatrix f id).rank = n ∧ C.rank = n } = p ^ (2 * n) * Z p (t - 2) s n := by
  rw [natCard_submatrix_rank_fiber (fun C : Matrix (Fin t) (Fin s) (ZMod p) ↦ C.submatrix f id)
    Matrix.rank Matrix.rank n n (p ^ (2 * n))
    fun B hB ↦ by rw [← hB]; exact natCard_matrix_twoRow_ext_rank_eq p ht f hij hfi hfj B,
    ← Z_eq_natCard_rank p (t - 2) s n hn]

/-- Count of `t × s` matrices over `ZMod p` whose `f`-row-submatrix has rank `n` and whose total
rank is `n + 1` (when `n ≤ t - 2`): `p ^ (2 * n) * (p + 1) * (p ^ (s - n) - 1) * Z p (t - 2) s n`.
-/
theorem natCard_matrix_twoRow_rank_add_one (p : ℕ) [Fact p.Prime] {t s : ℕ} (ht : 2 ≤ t)
    (f : Fin (t - 2) ↪ Fin t) {i j : Fin t} (hij : i ≠ j) (hfi : ∀ k, f k ≠ i)
    (hfj : ∀ k, f k ≠ j) (n : ℕ) (hn : n ≤ t - 2) :
    Nat.card { C : Matrix (Fin t) (Fin s) (ZMod p) //
        (C.submatrix f id).rank = n ∧ C.rank = n + 1 } =
      p ^ (2 * n) * (p + 1) * (p ^ (s - n) - 1) * Z p (t - 2) s n := by
  rw [natCard_submatrix_rank_fiber (fun C : Matrix (Fin t) (Fin s) (ZMod p) ↦ C.submatrix f id)
    Matrix.rank Matrix.rank n (n + 1) (p ^ (2 * n) * (p + 1) * (p ^ (s - n) - 1))
    fun B hB ↦ by rw [← hB]; exact natCard_matrix_twoRow_ext_rank_add_one p ht f hij hfi hfj B,
    ← Z_eq_natCard_rank p (t - 2) s n hn]

/-- Count of `t × s` matrices over `ZMod p` whose `f`-row-submatrix has rank `n` and whose total
rank is `n + 2` (when `n ≤ t - 2`):
`p ^ (2 * n) * (p ^ (s - n) - 1) * (p ^ (s - n) - p) * Z p (t - 2) s n`. -/
theorem natCard_matrix_twoRow_rank_add_two (p : ℕ) [Fact p.Prime] {t s : ℕ} (ht : 2 ≤ t)
    (f : Fin (t - 2) ↪ Fin t) {i j : Fin t} (hij : i ≠ j) (hfi : ∀ k, f k ≠ i)
    (hfj : ∀ k, f k ≠ j) (n : ℕ) (hn : n ≤ t - 2) :
    Nat.card { C : Matrix (Fin t) (Fin s) (ZMod p) //
        (C.submatrix f id).rank = n ∧ C.rank = n + 2 } =
      p ^ (2 * n) * (p ^ (s - n) - 1) * (p ^ (s - n) - p) * Z p (t - 2) s n := by
  rw [natCard_submatrix_rank_fiber (fun C : Matrix (Fin t) (Fin s) (ZMod p) ↦ C.submatrix f id)
    Matrix.rank Matrix.rank n (n + 2) (p ^ (2 * n) * (p ^ (s - n) - 1) * (p ^ (s - n) - p))
    fun B hB ↦ by rw [← hB]; exact natCard_matrix_twoRow_ext_rank_add_two p ht f hij hfi hfj B,
    ← Z_eq_natCard_rank p (t - 2) s n hn]

private def transposeTwoColFiberEquiv {F : Type*} [Field F] {t s : ℕ}
    (g : Fin (s - 2) ↪ Fin s) (B : Matrix (Fin t) (Fin (s - 2)) F) (k : ℕ) :
    { C : Matrix (Fin t) (Fin s) F // C.submatrix id g = B ∧ C.rank = k } ≃
      { D : Matrix (Fin s) (Fin t) F // D.submatrix g id = Bᵀ ∧ D.rank = k } where
  toFun C := ⟨C.1ᵀ, ⟨congrArg Matrix.transpose C.2.1, (Matrix.rank_transpose _).trans C.2.2⟩⟩
  invFun D := ⟨D.1ᵀ, ⟨(congrArg Matrix.transpose D.2.1).trans (Matrix.transpose_transpose B),
    (Matrix.rank_transpose _).trans D.2.2⟩⟩
  left_inv C := Subtype.ext (Matrix.transpose_transpose C.1)
  right_inv D := Subtype.ext (Matrix.transpose_transpose D.1)

/-- Number of `t × s` matrices over `ZMod p` restricting along column embedding `g` to `B` and
having rank `B.rank`: `p ^ (2 * B.rank)`. -/
theorem natCard_matrix_twoCol_ext_rank_eq (p : ℕ) [Fact p.Prime] {t s : ℕ} (hs : 2 ≤ s)
    (g : Fin (s - 2) ↪ Fin s) {j₁ j₂ : Fin s} (hj : j₁ ≠ j₂) (hgj₁ : ∀ l, g l ≠ j₁)
    (hgj₂ : ∀ l, g l ≠ j₂) (B : Matrix (Fin t) (Fin (s - 2)) (ZMod p)) :
    Nat.card { C : Matrix (Fin t) (Fin s) (ZMod p) //
        C.submatrix id g = B ∧ C.rank = B.rank } = p ^ (2 * B.rank) := by
  rw [Nat.card_congr (transposeTwoColFiberEquiv g B B.rank)]
  simpa only [Matrix.rank_transpose] using natCard_matrix_twoRow_ext_rank_eq p hs g hj hgj₁ hgj₂ Bᵀ

/-- Number of `t × s` matrices over `ZMod p` restricting along column embedding `g` to `B` and
having rank `B.rank + 1`: `p ^ (2 * B.rank) * (p + 1) * (p ^ (t - B.rank) - 1)`. -/
theorem natCard_matrix_twoCol_ext_rank_add_one (p : ℕ) [Fact p.Prime] {t s : ℕ} (hs : 2 ≤ s)
    (g : Fin (s - 2) ↪ Fin s) {j₁ j₂ : Fin s} (hj : j₁ ≠ j₂) (hgj₁ : ∀ l, g l ≠ j₁)
    (hgj₂ : ∀ l, g l ≠ j₂) (B : Matrix (Fin t) (Fin (s - 2)) (ZMod p)) :
    Nat.card { C : Matrix (Fin t) (Fin s) (ZMod p) //
        C.submatrix id g = B ∧ C.rank = B.rank + 1 } =
      p ^ (2 * B.rank) * (p + 1) * (p ^ (t - B.rank) - 1) := by
  rw [Nat.card_congr (transposeTwoColFiberEquiv g B (B.rank + 1))]
  simpa only [Matrix.rank_transpose] using
    natCard_matrix_twoRow_ext_rank_add_one p hs g hj hgj₁ hgj₂ Bᵀ

/-- Number of `t × s` matrices over `ZMod p` restricting along column embedding `g` to `B` and
having rank `B.rank + 2`: `p ^ (2 * B.rank) * (p ^ (t - B.rank) - 1) * (p ^ (t - B.rank) - p)`.
-/
theorem natCard_matrix_twoCol_ext_rank_add_two (p : ℕ) [Fact p.Prime] {t s : ℕ} (hs : 2 ≤ s)
    (g : Fin (s - 2) ↪ Fin s) {j₁ j₂ : Fin s} (hj : j₁ ≠ j₂) (hgj₁ : ∀ l, g l ≠ j₁)
    (hgj₂ : ∀ l, g l ≠ j₂) (B : Matrix (Fin t) (Fin (s - 2)) (ZMod p)) :
    Nat.card { C : Matrix (Fin t) (Fin s) (ZMod p) //
        C.submatrix id g = B ∧ C.rank = B.rank + 2 } =
      p ^ (2 * B.rank) * (p ^ (t - B.rank) - 1) * (p ^ (t - B.rank) - p) := by
  rw [Nat.card_congr (transposeTwoColFiberEquiv g B (B.rank + 2))]
  simpa only [Matrix.rank_transpose] using
    natCard_matrix_twoRow_ext_rank_add_two p hs g hj hgj₁ hgj₂ Bᵀ

/-- Count of `t × s` matrices over `ZMod p` whose `g`-column-submatrix has rank `n` and whose
total rank is `n` (when `n ≤ t`): `p ^ (2 * n) * Z p t (s - 2) n`. -/
theorem natCard_matrix_twoCol_rank_eq (p : ℕ) [Fact p.Prime] {t s : ℕ} (hs : 2 ≤ s)
    (g : Fin (s - 2) ↪ Fin s) {j₁ j₂ : Fin s} (hj : j₁ ≠ j₂) (hgj₁ : ∀ l, g l ≠ j₁)
    (hgj₂ : ∀ l, g l ≠ j₂) (n : ℕ) (hnt : n ≤ t) :
    Nat.card { C : Matrix (Fin t) (Fin s) (ZMod p) //
        (C.submatrix id g).rank = n ∧ C.rank = n } = p ^ (2 * n) * Z p t (s - 2) n := by
  rw [natCard_submatrix_rank_fiber (fun C : Matrix (Fin t) (Fin s) (ZMod p) ↦ C.submatrix id g)
    Matrix.rank Matrix.rank n n (p ^ (2 * n))
    fun B hB ↦ by rw [← hB]; exact natCard_matrix_twoCol_ext_rank_eq p hs g hj hgj₁ hgj₂ B,
    ← Z_eq_natCard_rank p t (s - 2) n hnt]

/-- Count of `t × s` matrices over `ZMod p` whose `g`-column-submatrix has rank `n` and whose
total rank is `n + 1` (when `n ≤ t`):
`p ^ (2 * n) * (p + 1) * (p ^ (t - n) - 1) * Z p t (s - 2) n`. -/
theorem natCard_matrix_twoCol_rank_add_one (p : ℕ) [Fact p.Prime] {t s : ℕ} (hs : 2 ≤ s)
    (g : Fin (s - 2) ↪ Fin s) {j₁ j₂ : Fin s} (hj : j₁ ≠ j₂) (hgj₁ : ∀ l, g l ≠ j₁)
    (hgj₂ : ∀ l, g l ≠ j₂) (n : ℕ) (hnt : n ≤ t) :
    Nat.card { C : Matrix (Fin t) (Fin s) (ZMod p) //
        (C.submatrix id g).rank = n ∧ C.rank = n + 1 } =
      p ^ (2 * n) * (p + 1) * (p ^ (t - n) - 1) * Z p t (s - 2) n := by
  rw [natCard_submatrix_rank_fiber (fun C : Matrix (Fin t) (Fin s) (ZMod p) ↦ C.submatrix id g)
    Matrix.rank Matrix.rank n (n + 1) (p ^ (2 * n) * (p + 1) * (p ^ (t - n) - 1))
    fun B hB ↦ by rw [← hB]; exact natCard_matrix_twoCol_ext_rank_add_one p hs g hj hgj₁ hgj₂ B,
    ← Z_eq_natCard_rank p t (s - 2) n hnt]

/-- Count of `t × s` matrices over `ZMod p` whose `g`-column-submatrix has rank `n` and whose
total rank is `n + 2` (when `n ≤ t`):
`p ^ (2 * n) * (p ^ (t - n) - 1) * (p ^ (t - n) - p) * Z p t (s - 2) n`. -/
theorem natCard_matrix_twoCol_rank_add_two (p : ℕ) [Fact p.Prime] {t s : ℕ} (hs : 2 ≤ s)
    (g : Fin (s - 2) ↪ Fin s) {j₁ j₂ : Fin s} (hj : j₁ ≠ j₂) (hgj₁ : ∀ l, g l ≠ j₁)
    (hgj₂ : ∀ l, g l ≠ j₂) (n : ℕ) (hnt : n ≤ t) :
    Nat.card { C : Matrix (Fin t) (Fin s) (ZMod p) //
        (C.submatrix id g).rank = n ∧ C.rank = n + 2 } =
      p ^ (2 * n) * (p ^ (t - n) - 1) * (p ^ (t - n) - p) * Z p t (s - 2) n := by
  rw [natCard_submatrix_rank_fiber (fun C : Matrix (Fin t) (Fin s) (ZMod p) ↦ C.submatrix id g)
    Matrix.rank Matrix.rank n (n + 2) (p ^ (2 * n) * (p ^ (t - n) - 1) * (p ^ (t - n) - p))
    fun B hB ↦ by rw [← hB]; exact natCard_matrix_twoCol_ext_rank_add_two p hs g hj hgj₁ hgj₂ B,
    ← Z_eq_natCard_rank p t (s - 2) n hnt]

/-- Kernel non-containment for two-row rank increase by `1`: if `C.submatrix f id` has rank `n`
and `C` has rank `n + 1`, then some vector `v` in `ker Cᵀ` is nonzero at `i` or `j`. -/
theorem exists_transpose_mulVec_eq_zero_ne_of_twoRow_rank_add_one {F : Type*} [Field F] {t s : ℕ}
    (ht : 2 ≤ t) (f : Fin (t - 2) ↪ Fin t) {i j : Fin t} (hij : i ≠ j)
    (hfi : ∀ k, f k ≠ i) (hfj : ∀ k, f k ≠ j) (C : Matrix (Fin t) (Fin s) F) {n : ℕ}
    (hsub : (C.submatrix f id).rank = n) (hC : C.rank = n + 1) :
    ∃ v : Fin t → F, Cᵀ *ᵥ v = 0 ∧ (v i ≠ 0 ∨ v j ≠ 0) := by
  by_contra hnone; push Not at hnone
  set B : Matrix (Fin (t - 2)) (Fin s) F := C.submatrix f id
  let e := twoRowComplementEquiv ht f hij hfi hfj
  let res : LinearMap.ker Cᵀ.mulVecLin →ₗ[F] LinearMap.ker Bᵀ.mulVecLin :=
    { toFun v := ⟨v.1 ∘ f, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext l
        obtain ⟨hvi, hvj⟩ := hnone v.1 (LinearMap.mem_ker.mp v.2)
        have hsum : (∑ k : Fin t, C k l * v.1 k) =
            ∑ k' : Fin (t - 2), C (f k') l * v.1 (f k') := by
          rw [← Fintype.sum_equiv e (fun x ↦ C (e x) l * v.1 (e x))
            (fun k ↦ C k l * v.1 k) fun _ ↦ rfl, Fintype.sum_sum_type, Fin.sum_univ_two]
          simp [e, hvi, hvj]
        simpa [Matrix.mulVec, dotProduct, B] using
          hsum.symm.trans (congrFun (LinearMap.mem_ker.mp v.2) l)⟩
      map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hinj : Function.Injective res := by
    rw [injective_iff_map_eq_zero]; intro v hv
    obtain ⟨hvi, hvj⟩ := hnone v.1 (LinearMap.mem_ker.mp v.2)
    have hvf : ∀ k', v.1 (f k') = 0 := fun k' ↦ congrFun (congrArg Subtype.val hv) k'
    apply Subtype.ext; ext x; obtain ⟨y, rfl⟩ := e.surjective x
    rcases y with k' | a
    · simp [e, hvf]
    · fin_cases a <;> simp [e, hvi, hvj]
  have hle_ker := LinearMap.finrank_le_finrank_of_injective hinj
  have hC_dim := LinearMap.finrank_range_add_finrank_ker Cᵀ.mulVecLin
  have hB_dim := LinearMap.finrank_range_add_finrank_ker Bᵀ.mulVecLin
  have hCr : Module.finrank F (LinearMap.range Cᵀ.mulVecLin) = n + 1 := by
    change Cᵀ.rank = n + 1; rw [Matrix.rank_transpose, hC]
  have hBr : Module.finrank F (LinearMap.range Bᵀ.mulVecLin) = n := by
    change Bᵀ.rank = n; rw [Matrix.rank_transpose, hsub]
  rw [Module.finrank_fin_fun, hCr] at hC_dim; rw [Module.finrank_fin_fun, hBr] at hB_dim; omega

/-- Kernel non-containment for two-column rank increase by `1`: if `C.submatrix id g` has rank
`n` and `C` has rank `n + 1`, then some vector `w` in `ker C` is nonzero at `j₁` or `j₂`. -/
theorem exists_mulVec_eq_zero_ne_of_twoCol_rank_add_one {F : Type*} [Field F] {t s : ℕ}
    (hs : 2 ≤ s) (g : Fin (s - 2) ↪ Fin s) {j₁ j₂ : Fin s} (hj : j₁ ≠ j₂)
    (hgj₁ : ∀ l, g l ≠ j₁) (hgj₂ : ∀ l, g l ≠ j₂) (C : Matrix (Fin t) (Fin s) F) {n : ℕ}
    (hsub : (C.submatrix id g).rank = n) (hC : C.rank = n + 1) :
    ∃ w : Fin s → F, C *ᵥ w = 0 ∧ (w j₁ ≠ 0 ∨ w j₂ ≠ 0) := by
  have hsubT : (Cᵀ.submatrix g id).rank = n := by
    change ((C.submatrix id g)ᵀ).rank = n; rw [Matrix.rank_transpose, hsub]
  simpa only [Matrix.transpose_transpose] using
    exists_transpose_mulVec_eq_zero_ne_of_twoRow_rank_add_one hs g hj hgj₁ hgj₂ Cᵀ hsubT
      ((Matrix.rank_transpose C).trans hC)

end TwoRowColExtensions

/-! ### 2. One-Row + One-Column Extension Rank and Kernel Counts (Form `(C)`) -/

section RowColExtensions

/-- Block extension matrix `[B | colOff ; rowOff | z]` of `B : Matrix (Fin t') (Fin s') F` by
one column `colOff`, one row `rowOff`, and corner entry `z`. -/
def extMat {F : Type*} {t' s' : ℕ} (B : Matrix (Fin t') (Fin s') F) (colOff : Fin t' → F)
    (rowOff : Fin s' → F) (z : F) : Matrix (Fin t' ⊕ Unit) (Fin s' ⊕ Unit) F :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl k', Sum.inl l' => B k' l'
    | Sum.inl k', Sum.inr _ => colOff k'
    | Sum.inr _, Sum.inl l' => rowOff l'
    | Sum.inr _, Sum.inr _ => z

/-- Definitional unfolding of `extMat`. -/
theorem extMat_def {F : Type*} {t' s' : ℕ} (B : Matrix (Fin t') (Fin s') F)
    (colOff : Fin t' → F) (rowOff : Fin s' → F) (z : F) :
    extMat B colOff rowOff z = Matrix.of fun r c ↦ match r, c with
      | Sum.inl k', Sum.inl l' => B k' l'
      | Sum.inl k', Sum.inr _ => colOff k'
      | Sum.inr _, Sum.inl l' => rowOff l'
      | Sum.inr _, Sum.inr _ => z := by rfl

@[simp] theorem extMat_inl_inl {F : Type*} {t' s' : ℕ} (B : Matrix (Fin t') (Fin s') F)
    (colOff : Fin t' → F) (rowOff : Fin s' → F) (z : F) (k' : Fin t') (l' : Fin s') :
    extMat B colOff rowOff z (Sum.inl k') (Sum.inl l') = B k' l' := by rfl

@[simp] theorem extMat_inl_inr {F : Type*} {t' s' : ℕ} (B : Matrix (Fin t') (Fin s') F)
    (colOff : Fin t' → F) (rowOff : Fin s' → F) (z : F) (k' : Fin t') (u : Unit) :
    extMat B colOff rowOff z (Sum.inl k') (Sum.inr u) = colOff k' := by rfl

@[simp] theorem extMat_inr_inl {F : Type*} {t' s' : ℕ} (B : Matrix (Fin t') (Fin s') F)
    (colOff : Fin t' → F) (rowOff : Fin s' → F) (z : F) (u : Unit) (l' : Fin s') :
    extMat B colOff rowOff z (Sum.inr u) (Sum.inl l') = rowOff l' := by rfl

@[simp] theorem extMat_inr_inr {F : Type*} {t' s' : ℕ} (B : Matrix (Fin t') (Fin s') F)
    (colOff : Fin t' → F) (rowOff : Fin s' → F) (z : F) (u₁ u₂ : Unit) :
    extMat B colOff rowOff z (Sum.inr u₁) (Sum.inr u₂) = z := by rfl

theorem extMat_transpose {F : Type*} {t' s' : ℕ} (B : Matrix (Fin t') (Fin s') F)
    (colOff : Fin t' → F) (rowOff : Fin s' → F) (z : F) :
    (extMat B colOff rowOff z)ᵀ = extMat Bᵀ rowOff colOff z := by
  ext r c; rcases r with l' | u₁ <;> rcases c with k' | u₂ <;> simp

private theorem rank_stackOneRow {F ι κ : Type*} [Field F] [Finite ι] [Fintype κ]
    (B : Matrix ι κ F) {v : κ → F} (hv : v ∉ Submodule.span F (Set.range B.row)) :
    (Matrix.of (Sum.elim B.row fun _ : Unit ↦ v)).rank = B.rank + 1 := by
  let M := Matrix.of (Sum.elim B.row fun _ : Unit ↦ v)
  have hrange : Set.range M.row = insert v (Set.range B.row) := by
    ext w; simp only [Set.mem_range, Set.mem_insert_iff]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, ?_⟩
    · subst hx; rcases x with i | ⟨⟩
      exacts [Or.inr ⟨i, by ext; simp [M]⟩, Or.inl (by ext; simp [M])]
    · rintro (rfl | ⟨i, rfl⟩)
      exacts [⟨Sum.inr (), by ext; simp [M]⟩, ⟨Sum.inl i, by ext; simp [M]⟩]
  rw [Matrix.rank_eq_finrank_span_row M, Matrix.rank_eq_finrank_span_row B, hrange,
    Submodule.span_insert, finrank_span_singleton_sup_eq_add_one hv]

private theorem mem_span_row_iff_exists_mulVec {F : Type*} [Field F] {t' s' : ℕ}
    (B : Matrix (Fin t') (Fin s') F) (rowOff : Fin s' → F) :
    rowOff ∈ Submodule.span F (Set.range B.row) ↔ ∃ r₀ : Fin t' → F, Bᵀ *ᵥ r₀ = rowOff := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor <;>
  · rintro ⟨r₀, rfl⟩; refine ⟨r₀, funext fun l' ↦ ?_⟩; simp [Matrix.mulVec, dotProduct, mul_comm]

private theorem mem_span_col_iff_exists_mulVec {F : Type*} [Field F] {t' s' : ℕ}
    (B : Matrix (Fin t') (Fin s') F) (colOff : Fin t' → F) :
    colOff ∈ Submodule.span F (Set.range B.col) ↔ ∃ c₀ : Fin s' → F, B *ᵥ c₀ = colOff := by
  have hcol : Set.range B.col = Set.range Bᵀ.row := rfl
  rw [hcol, mem_span_row_iff_exists_mulVec Bᵀ colOff, Matrix.transpose_transpose]

/-- Independence of the Schur scalar `dotProduct r₀ colOff = dotProduct rowOff c₀` from the
witnesses `Bᵀ *ᵥ r₀ = rowOff` and `B *ᵥ c₀ = colOff`. -/
theorem dotProduct_eq_of_transpose_mulVec_eq {F : Type*} [Field F] {t' s' : ℕ}
    (B : Matrix (Fin t') (Fin s') F) {r₀ : Fin t' → F} {c₀ : Fin s' → F} {rowOff : Fin s' → F}
    {colOff : Fin t' → F} (hr : Bᵀ *ᵥ r₀ = rowOff) (hc : B *ᵥ c₀ = colOff) :
    dotProduct r₀ colOff = dotProduct rowOff c₀ := by
  rw [← hr, ← hc, ← Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

private def rowShearMat {F : Type*} [Ring F] {t' : ℕ} (r₀ : Fin t' → F) :
    Matrix (Fin t' ⊕ Unit) (Fin t' ⊕ Unit) F :=
  Matrix.of fun a b ↦ match a, b with
    | Sum.inl k₁, Sum.inl k₂ => if k₁ = k₂ then 1 else 0
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr _, Sum.inl k₂ => r₀ k₂
    | Sum.inr _, Sum.inr _ => 1

private theorem rowShearMat_mul {F : Type*} [Ring F] {t' : ℕ} (r₀ s₀ : Fin t' → F) :
    rowShearMat r₀ * rowShearMat s₀ = rowShearMat (r₀ + s₀) := by
  classical
  ext a b; rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  rcases a with k₁ | u₁ <;> rcases b with k₂ | u₂ <;>
    simp [rowShearMat, mul_ite, Finset.sum_ite_eq']

private theorem rowShearMat_zero {F : Type*} [Ring F] {t' : ℕ} :
    rowShearMat (0 : Fin t' → F) = 1 := by
  classical
  ext a b; rcases a with k₁ | u₁ <;> rcases b with k₂ | u₂ <;> simp [rowShearMat, Matrix.one_apply]

private def rowShearUnit {F : Type*} [Ring F] {t' : ℕ} (r₀ : Fin t' → F) :
    (Matrix (Fin t' ⊕ Unit) (Fin t' ⊕ Unit) F)ˣ where
  val := rowShearMat r₀
  inv := rowShearMat (-r₀)
  val_inv := by rw [rowShearMat_mul, add_neg_cancel, rowShearMat_zero]
  inv_val := by rw [rowShearMat_mul, neg_add_cancel, rowShearMat_zero]

private theorem rowShearMat_transpose_mulVec_inr {F : Type*} [Ring F] {t' : ℕ} (r₀ : Fin t' → F)
    (v : Fin t' ⊕ Unit → F) : ((rowShearMat r₀)ᵀ *ᵥ v) (Sum.inr ()) = v (Sum.inr ()) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  simp [rowShearMat]

private theorem rank_units_mul {F α β : Type*} [Field F] [Fintype α] [Fintype β]
    [DecidableEq α] (U : (Matrix α α F)ˣ) (M : Matrix α β F) : (U.1 * M).rank = M.rank :=
  le_antisymm (Matrix.rank_mul_le_right U.1 M) (by
    have h := Matrix.rank_mul_le_right U.inv (U.1 * M)
    rwa [← Matrix.mul_assoc, U.inv_val, Matrix.one_mul] at h)

private theorem rank_mul_units {F α β : Type*} [Field F] [Fintype β]
    [DecidableEq β] (M : Matrix α β F) (V : (Matrix β β F)ˣ) : (M * V.1).rank = M.rank :=
  le_antisymm (Matrix.rank_mul_le_left M V.1) (by
    have h := Matrix.rank_mul_le_left (M * V.1) V.inv
    rwa [Matrix.mul_assoc, V.val_inv, Matrix.mul_one] at h)

private theorem rowShearMat_mul_extMat {F : Type*} [Field F] {t' s' : ℕ}
    (B : Matrix (Fin t') (Fin s') F) (colOff : Fin t' → F) {rowOff : Fin s' → F}
    {r₀ : Fin t' → F} (hr : Bᵀ *ᵥ r₀ = rowOff) (z : F) :
    rowShearMat (-r₀) * extMat B colOff rowOff z =
      extMat B colOff 0 (z - dotProduct r₀ colOff) := by
  ext a b; rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  rcases a with k' | u₁ <;> rcases b with l' | u₂
  · simp [rowShearMat]
  · simp [rowShearMat]
  · have hrl : -∑ k : Fin t', r₀ k * B k l' + rowOff l' = 0 := by
      have h := congrFun hr l'
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at h
      rw [show (∑ k : Fin t', r₀ k * B k l') = rowOff l' by simpa [mul_comm] using h,
        neg_add_cancel]
    simpa [rowShearMat, neg_mul, Finset.sum_neg_distrib] using hrl
  · simp [rowShearMat, dotProduct, sub_eq_add_neg, add_comm]

private theorem extMat_mul_colShearMat {F : Type*} [Field F] {t' s' : ℕ}
    (B : Matrix (Fin t') (Fin s') F) {colOff : Fin t' → F} {c₀ : Fin s' → F}
    (hc : B *ᵥ c₀ = colOff) (rowOff : Fin s' → F) (z : F) :
    extMat B colOff rowOff z * (rowShearMat (-c₀))ᵀ =
      extMat B 0 rowOff (z - dotProduct rowOff c₀) := by
  have hT := rowShearMat_mul_extMat Bᵀ rowOff (by simpa using hc) z
  simpa [extMat_transpose, Matrix.transpose_mul, dotProduct_comm] using congrArg Matrix.transpose hT

private theorem rank_extMat_zero_col {F : Type*} [Field F] {t' s' : ℕ}
    (B : Matrix (Fin t') (Fin s') F) (rowOff : Fin s' → F) (d : F) :
    ((extMat B 0 rowOff d).rank = B.rank ↔ d = 0 ∧ rowOff ∈ Submodule.span F (Set.range B.row)) ∧
      ((extMat B 0 rowOff d).rank = B.rank + 1 ↔
        d ≠ 0 ∨ rowOff ∉ Submodule.span F (Set.range B.row)) := by
  let ι : (Fin s' → F) →ₗ[F] (Fin s' ⊕ Unit → F) :=
    { toFun u := Sum.elim u 0, map_add' _ _ := by ext x; rcases x with _ | _ <;> simp
      map_smul' _ _ := by ext x; rcases x with _ | _ <;> simp }
  let W₀ : Submodule F (Fin s' ⊕ Unit → F) := Submodule.map ι (Submodule.span F (Set.range B.row))
  have hW₀_dim : Module.finrank F W₀ = B.rank := by
    rw [Matrix.rank_eq_finrank_span_row B]
    exact (Submodule.equivMapOfInjective ι
      (fun u v h ↦ funext fun l' ↦ congrFun h (Sum.inl l')) _).symm.finrank_eq
  let v := Sum.elim rowOff (fun _ : Unit ↦ d)
  have hspan : Submodule.span F (Set.range (extMat B 0 rowOff d).row) = (F ∙ v) ⊔ W₀ := by
    have hrange : Set.range (extMat B 0 rowOff d).row = insert v (ι '' Set.range B.row) := by
      ext w; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_image]
      refine ⟨fun ⟨x, hx⟩ ↦ ?_, ?_⟩
      · subst hx; rcases x with k' | ⟨⟩
        · exact Or.inr ⟨B.row k', ⟨k', rfl⟩, by ext y; rcases y with l' | u <;> simp [ι]⟩
        · exact Or.inl (by ext y; rcases y with l' | u <;> simp [v])
      · rintro (rfl | ⟨u, ⟨k', rfl⟩, rfl⟩)
        exacts [⟨Sum.inr (), by ext y; rcases y with l' | u <;> simp [v]⟩,
          ⟨Sum.inl k', by ext y; rcases y with l' | u <;> simp [ι]⟩]
    rw [hrange, Submodule.span_insert, Submodule.span_image]
  have hv_mem : v ∈ W₀ ↔ d = 0 ∧ rowOff ∈ Submodule.span F (Set.range B.row) := by
    refine ⟨fun ⟨u, hu, huv⟩ ↦ ?_, fun ⟨hd, hrow⟩ ↦ ?_⟩
    · have hu_eq : u = rowOff := funext fun l' ↦ congrFun huv (Sum.inl l')
      exact ⟨(congrFun huv (Sum.inr ())).symm, hu_eq ▸ hu⟩
    · subst hd; exact ⟨rowOff, hrow, by ext y; rcases y with l' | u <;> simp [ι, v]⟩
  rw [Matrix.rank_eq_finrank_span_row, hspan]
  by_cases hv : v ∈ W₀
  · rw [sup_eq_right.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)), hW₀_dim]
    obtain ⟨hd, hrow⟩ := hv_mem.mp hv; simp [hd, hrow]
  · rw [finrank_span_singleton_sup_eq_add_one hv, hW₀_dim]
    have hna : ¬(d = 0 ∧ rowOff ∈ Submodule.span F (Set.range B.row)) := fun h ↦ hv (hv_mem.mpr h)
    have hno : d ≠ 0 ∨ rowOff ∉ Submodule.span F (Set.range B.row) := not_and_or.mp hna
    simp [hna, hno]

private theorem extMat_mem_ker_inr_eq_zero {F : Type*} [Field F] {t' s' : ℕ}
    (B : Matrix (Fin t') (Fin s') F) {colOff : Fin t' → F} {rowOff : Fin s' → F}
    {r₀ : Fin t' → F} {c₀ : Fin s' → F} (hr : Bᵀ *ᵥ r₀ = rowOff) (hc : B *ᵥ c₀ = colOff)
    {z : F} (hz : z ≠ dotProduct r₀ colOff) (v : Fin t' ⊕ Unit → F)
    (hv : (extMat B colOff rowOff z)ᵀ *ᵥ v = 0) : v (Sum.inr ()) = 0 := by
  let U := rowShearUnit (-r₀)
  let Vt : (Matrix (Fin s' ⊕ Unit) (Fin s' ⊕ Unit) F)ˣ :=
    { val := (rowShearUnit (-c₀)).1ᵀ, inv := (rowShearUnit (-c₀)).invᵀ
      val_inv := by
        rw [← Matrix.transpose_mul, (rowShearUnit (-c₀)).inv_val, Matrix.transpose_one]
      inv_val := by
        rw [← Matrix.transpose_mul, (rowShearUnit (-c₀)).val_inv, Matrix.transpose_one] }
  let d := z - dotProduct r₀ colOff
  have hM₁ : U.1 * extMat B colOff rowOff z * Vt.1 = extMat B 0 0 d := by
    change rowShearMat (-r₀) * extMat B colOff rowOff z * (rowShearMat (-c₀))ᵀ = extMat B 0 0 d
    rw [rowShearMat_mul_extMat B colOff hr z]
    simpa [d] using extMat_mul_colShearMat B hc (0 : Fin s' → F) d
  let v' := (U⁻¹).1ᵀ *ᵥ v
  have hv_eq : U.1ᵀ *ᵥ v' = v := by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, U.inv_mul, Matrix.transpose_one,
      Matrix.one_mulVec]
  have hM₁v : (extMat B 0 0 d)ᵀ *ᵥ v' = 0 := by
    calc (extMat B 0 0 d)ᵀ *ᵥ v'
        = (Vt.1ᵀ * ((extMat B colOff rowOff z)ᵀ * U.1ᵀ)) *ᵥ v' := by
            rw [← hM₁, Matrix.transpose_mul, Matrix.transpose_mul]
      _ = Vt.1ᵀ *ᵥ ((extMat B colOff rowOff z)ᵀ *ᵥ (U.1ᵀ *ᵥ v')) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hv_eq, hv, Matrix.mulVec_zero]
  have hinr : ((extMat B 0 0 d)ᵀ *ᵥ v') (Sum.inr ()) = d * v' (Sum.inr ()) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]; simp
  have hv'0 : v' (Sum.inr ()) = 0 :=
    (mul_eq_zero.mp ((congrFun hM₁v (Sum.inr ())).symm.trans hinr).symm).resolve_left
      (sub_ne_zero.mpr hz)
  rw [← hv_eq]; change ((rowShearMat (-r₀))ᵀ *ᵥ v') (Sum.inr ()) = 0
  rwa [rowShearMat_transpose_mulVec_inr]

/-- Rank and kernel behavior of `extMat B colOff rowOff z` when `rowOff ∈ rowSpan B` and
`colOff ∈ colSpan B` (`Bᵀ *ᵥ r₀ = rowOff` and `B *ᵥ c₀ = colOff`). -/
theorem extMat_rank_ker_of_mem_rowSpan_mem_colSpan {F : Type*} [Field F] {t' s' : ℕ}
    (B : Matrix (Fin t') (Fin s') F) {colOff : Fin t' → F} {rowOff : Fin s' → F}
    {r₀ : Fin t' → F} {c₀ : Fin s' → F} (hr : Bᵀ *ᵥ r₀ = rowOff) (hc : B *ᵥ c₀ = colOff)
    (z : F) :
    ((extMat B colOff rowOff z).rank = B.rank ↔ z = dotProduct r₀ colOff) ∧
      ((extMat B colOff rowOff z).rank = B.rank + 1 ↔ z ≠ dotProduct r₀ colOff) ∧
      (z ≠ dotProduct r₀ colOff →
        (∀ v : Fin t' ⊕ Unit → F, (extMat B colOff rowOff z)ᵀ *ᵥ v = 0 → v (Sum.inr ()) = 0) ∧
        (∀ w : Fin s' ⊕ Unit → F, extMat B colOff rowOff z *ᵥ w = 0 → w (Sum.inr ()) = 0)) := by
  let U := rowShearUnit (-r₀)
  let V := rowShearUnit (-c₀)
  let Vt : (Matrix (Fin s' ⊕ Unit) (Fin s' ⊕ Unit) F)ˣ :=
    { val := V.1ᵀ, inv := V.invᵀ
      val_inv := by rw [← Matrix.transpose_mul, V.inv_val, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, V.val_inv, Matrix.transpose_one] }
  let d := z - dotProduct r₀ colOff
  have hM₁ : U.1 * extMat B colOff rowOff z * Vt.1 = extMat B 0 0 d := by
    change rowShearMat (-r₀) * extMat B colOff rowOff z * (rowShearMat (-c₀))ᵀ = extMat B 0 0 d
    rw [rowShearMat_mul_extMat B colOff hr z]
    simpa [d] using extMat_mul_colShearMat B hc (0 : Fin s' → F) d
  have hrank : (extMat B colOff rowOff z).rank = (extMat B 0 0 d).rank := by
    rw [← hM₁, rank_mul_units (U.1 * extMat B colOff rowOff z) Vt,
      rank_units_mul U (extMat B colOff rowOff z)]
  have hzero := rank_extMat_zero_col B (0 : Fin s' → F) d
  have h0_mem : (0 : Fin s' → F) ∈ Submodule.span F (Set.range B.row) := Submodule.zero_mem _
  refine ⟨by rw [hrank, hzero.1, sub_eq_zero]; simp [h0_mem],
    by rw [hrank, hzero.2, ne_eq, sub_eq_zero]; simp [h0_mem], fun hz ↦ ⟨
      extMat_mem_ker_inr_eq_zero B hr hc hz,
      fun w hw ↦ by
        have hz' : z ≠ dotProduct c₀ rowOff := by
          rwa [dotProduct_comm, ← dotProduct_eq_of_transpose_mulVec_eq B hr hc]
        exact extMat_mem_ker_inr_eq_zero Bᵀ (by simpa using hc) (by simpa using hr) hz' w
          (by simpa [extMat_transpose] using hw)⟩⟩

/-- Rank and kernel behavior of `extMat B colOff rowOff z` when `rowOff ∈ rowSpan B` and
`colOff ∉ colSpan B`. -/
theorem extMat_rank_ker_of_mem_rowSpan_not_colSpan {F : Type*} [Field F] {t' s' : ℕ}
    (B : Matrix (Fin t') (Fin s') F) {colOff : Fin t' → F} {rowOff : Fin s' → F}
    (hrow : rowOff ∈ Submodule.span F (Set.range B.row))
    (hcol : colOff ∉ Submodule.span F (Set.range B.col)) (z : F) :
    (extMat B colOff rowOff z).rank = B.rank + 1 ∧
      ∃ v : Fin t' ⊕ Unit → F, (extMat B colOff rowOff z)ᵀ *ᵥ v = 0 ∧ v (Sum.inr ()) ≠ 0 := by
  obtain ⟨r₀, hr⟩ := (mem_span_row_iff_exists_mulVec B rowOff).mp hrow
  let U := rowShearUnit (-r₀)
  let d := z - dotProduct r₀ colOff
  have hM₁ : U.1 * extMat B colOff rowOff z = extMat B colOff 0 d :=
    rowShearMat_mul_extMat B colOff hr z
  have hcolT : colOff ∉ Submodule.span F (Set.range Bᵀ.row) := hcol
  have hrank : (extMat B colOff rowOff z).rank = B.rank + 1 := by
    rw [← rank_units_mul U (extMat B colOff rowOff z), hM₁, ← Matrix.rank_transpose,
      extMat_transpose, ← Matrix.rank_transpose B]
    exact (rank_extMat_zero_col Bᵀ colOff d).2.mpr (Or.inr hcolT)
  have hex_u₀ : ∃ u₀ : Fin t' → F, Bᵀ *ᵥ u₀ = 0 ∧ dotProduct colOff u₀ ≠ 0 := by
    by_contra hnone; push Not at hnone
    let B' : Matrix (Fin s' ⊕ Unit) (Fin t') F := Matrix.of (Sum.elim Bᵀ.row fun _ ↦ colOff)
    have hker : LinearMap.ker B'.mulVecLin = LinearMap.ker Bᵀ.mulVecLin := by
      ext u; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Matrix.mulVec,
        dotProduct]
      refine ⟨fun h l' ↦ by simpa [B'] using h (Sum.inl l'), fun h x ↦ ?_⟩
      rcases x with l' | u'
      · simpa [B'] using h l'
      · simpa [B', dotProduct] using hnone u (funext h)
    have hdim1 := LinearMap.finrank_range_add_finrank_ker B'.mulVecLin
    have hdim2 := LinearMap.finrank_range_add_finrank_ker Bᵀ.mulVecLin
    have hB'r : B'.rank = Bᵀ.rank + 1 := rank_stackOneRow Bᵀ hcolT
    change B'.rank + Module.finrank F (LinearMap.ker B'.mulVecLin) =
      Module.finrank F (Fin t' → F) at hdim1
    change Bᵀ.rank + Module.finrank F (LinearMap.ker Bᵀ.mulVecLin) =
      Module.finrank F (Fin t' → F) at hdim2
    rw [hker] at hdim1; omega
  obtain ⟨u₀, hu₀, hdot⟩ := hex_u₀
  let c : F := -d / dotProduct colOff u₀
  let v' : Fin t' ⊕ Unit → F := Sum.elim (c • u₀) (fun _ ↦ 1)
  refine ⟨hrank, U.1ᵀ *ᵥ v', ?_, ?_⟩
  · have hM₁v : (extMat B colOff 0 d)ᵀ *ᵥ v' = 0 := by
      ext x; rcases x with l' | u
      · rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
        have h0 := congrFun hu₀ l'
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at h0
        simp only [Matrix.transpose_apply, extMat_inl_inl, extMat_inr_inl, Sum.elim_inl,
          Sum.elim_inr, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, add_zero, v']
        calc ∑ k' : Fin t', B k' l' * (c * u₀ k')
            = c * ∑ k' : Fin t', B k' l' * u₀ k' := by rw [Finset.mul_sum]; congr; ext; ring
          _ = 0 := by rw [h0, mul_zero]
      · rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
        have hsum : (∑ k' : Fin t', colOff k' * (c * u₀ k')) = c * dotProduct colOff u₀ := by
          rw [dotProduct, Finset.mul_sum]; congr; ext; ring
        simp only [Matrix.transpose_apply, extMat_inl_inr, extMat_inr_inr, Sum.elim_inl,
          Sum.elim_inr, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_one, v']
        rw [hsum]; dsimp only [c]; field_simp [hdot]; ring
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hM₁, hM₁v]
  · change ((rowShearMat (-r₀))ᵀ *ᵥ v') (Sum.inr ()) ≠ 0
    rw [rowShearMat_transpose_mulVec_inr]; simp [v']

/-- Rank and kernel behavior of `extMat B colOff rowOff z` when `rowOff ∉ rowSpan B` and
`colOff ∈ colSpan B`. -/
theorem extMat_rank_ker_of_not_rowSpan_mem_colSpan {F : Type*} [Field F] {t' s' : ℕ}
    (B : Matrix (Fin t') (Fin s') F) {colOff : Fin t' → F} {rowOff : Fin s' → F}
    (hrow : rowOff ∉ Submodule.span F (Set.range B.row))
    (hcol : colOff ∈ Submodule.span F (Set.range B.col)) (z : F) :
    (extMat B colOff rowOff z).rank = B.rank + 1 ∧
      ∃ w : Fin s' ⊕ Unit → F, extMat B colOff rowOff z *ᵥ w = 0 ∧ w (Sum.inr ()) ≠ 0 := by
  have hT := extMat_rank_ker_of_mem_rowSpan_not_colSpan Bᵀ hcol hrow z
  rwa [← extMat_transpose, Matrix.rank_transpose, Matrix.rank_transpose, Matrix.transpose_transpose]
    at hT

/-- Rank of `extMat B colOff rowOff z` when `rowOff ∉ rowSpan B` and `colOff ∉ colSpan B`:
always `B.rank + 2`. -/
theorem extMat_rank_of_not_rowSpan_not_colSpan {F : Type*} [Field F] {t' s' : ℕ}
    (B : Matrix (Fin t') (Fin s') F) {colOff : Fin t' → F} {rowOff : Fin s' → F}
    (hrow : rowOff ∉ Submodule.span F (Set.range B.row))
    (hcol : colOff ∉ Submodule.span F (Set.range B.col)) (z : F) :
    (extMat B colOff rowOff z).rank = B.rank + 2 := by
  let M := extMat B colOff rowOff z
  let M₀ : Matrix (Fin t') (Fin s' ⊕ Unit) F := M.submatrix Sum.inl id
  have hM₀_rank : M₀.rank = B.rank + 1 := by
    have hM₀T : M₀ᵀ = Matrix.of (Sum.elim Bᵀ.row fun _ ↦ colOff) := by
      ext c k'; rcases c with l' | u <;> simp [M₀, M]
    rw [← Matrix.rank_transpose M₀, ← Matrix.rank_transpose B, hM₀T]
    exact rank_stackOneRow Bᵀ hcol
  let v := Sum.elim rowOff (fun _ : Unit ↦ z)
  have hv_not : v ∉ Submodule.span F (Set.range M₀.row) := by
    intro hmem
    let proj : (Fin s' ⊕ Unit → F) →ₗ[F] (Fin s' → F) :=
      { toFun u := u ∘ Sum.inl, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    have hsub : Submodule.map proj (Submodule.span F (Set.range M₀.row)) ≤
        Submodule.span F (Set.range B.row) := by
      rw [Submodule.map_span, Submodule.span_le]; rintro w ⟨u, ⟨k', rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨k', by ext l'; simp [proj, M₀, M]⟩
    exact hrow (by simpa [proj, v] using hsub (Submodule.mem_map_of_mem hmem))
  have hM : M = Matrix.of (Sum.elim M₀.row fun _ : Unit ↦ v) := by
    ext r c; rcases r with k' | u₁ <;> rcases c with l' | u₂ <;> simp [M₀, M, v]
  change M.rank = B.rank + 2; rw [hM, rank_stackOneRow M₀ hv_not, hM₀_rank]

private noncomputable def schurZ {F : Type*} [Field F] {t' s' : ℕ}
    (B : Matrix (Fin t') (Fin s') F) (colOff : Fin t' → F)
    (rowOff : ↥(Submodule.span F (Set.range B.row))) : F :=
  dotProduct (Classical.choose ((mem_span_row_iff_exists_mulVec B rowOff.1).mp rowOff.2)) colOff

private theorem extMat_mem_both_spec {F : Type*} [Field F] {t' s' : ℕ}
    (B : Matrix (Fin t') (Fin s') F) {colOff : Fin t' → F} {rowOff : Fin s' → F}
    (hcol : colOff ∈ Submodule.span F (Set.range B.col))
    (hrow : rowOff ∈ Submodule.span F (Set.range B.row)) (z : F) :
    ((extMat B colOff rowOff z).rank = B.rank ↔ z = schurZ B colOff ⟨rowOff, hrow⟩) ∧
      ((extMat B colOff rowOff z).rank = B.rank + 1 ↔ z ≠ schurZ B colOff ⟨rowOff, hrow⟩) ∧
      (z ≠ schurZ B colOff ⟨rowOff, hrow⟩ →
        (∀ v : Fin t' ⊕ Unit → F, (extMat B colOff rowOff z)ᵀ *ᵥ v = 0 → v (Sum.inr ()) = 0) ∧
        (∀ w : Fin s' ⊕ Unit → F, extMat B colOff rowOff z *ᵥ w = 0 → w (Sum.inr ()) = 0)) := by
  obtain ⟨c₀, hc₀⟩ := (mem_span_col_iff_exists_mulVec B colOff).mp hcol
  exact extMat_rank_ker_of_mem_rowSpan_mem_colSpan B
    (Classical.choose_spec ((mem_span_row_iff_exists_mulVec B rowOff).mp hrow)) hc₀ z

private theorem extMat_rank_eq_iff {F : Type*} [Field F] {t' s' : ℕ}
    (B : Matrix (Fin t') (Fin s') F) (colOff : Fin t' → F) (rowOff : Fin s' → F) (z : F) :
    (extMat B colOff rowOff z).rank = B.rank ↔
      ∃ (_ : colOff ∈ Submodule.span F (Set.range B.col))
        (hr : rowOff ∈ Submodule.span F (Set.range B.row)), z = schurZ B colOff ⟨rowOff, hr⟩ := by
  refine ⟨fun hrank ↦ ?_, fun ⟨hcol, hrow, hz⟩ ↦ (extMat_mem_both_spec B hcol hrow z).1.mpr hz⟩
  by_cases hrow : rowOff ∈ Submodule.span F (Set.range B.row)
  · by_cases hcol : colOff ∈ Submodule.span F (Set.range B.col)
    · exact ⟨hcol, hrow, (extMat_mem_both_spec B hcol hrow z).1.mp hrank⟩
    · have h := (extMat_rank_ker_of_mem_rowSpan_not_colSpan B hrow hcol z).1; omega
  · by_cases hcol : colOff ∈ Submodule.span F (Set.range B.col)
    · have h := (extMat_rank_ker_of_not_rowSpan_mem_colSpan B hrow hcol z).1; omega
    · have h := extMat_rank_of_not_rowSpan_not_colSpan B hrow hcol z; omega

private theorem extMat_rank_add_one_ker_zero_iff {F : Type*} [Field F] {t' s' : ℕ}
    (B : Matrix (Fin t') (Fin s') F) (colOff : Fin t' → F) (rowOff : Fin s' → F) (z : F) :
    ((extMat B colOff rowOff z).rank = B.rank + 1 ∧
      (∀ v, (extMat B colOff rowOff z)ᵀ *ᵥ v = 0 → v (Sum.inr ()) = 0) ∧
      (∀ w, extMat B colOff rowOff z *ᵥ w = 0 → w (Sum.inr ()) = 0)) ↔
      ∃ (_ : colOff ∈ Submodule.span F (Set.range B.col))
        (hr : rowOff ∈ Submodule.span F (Set.range B.row)), z ≠ schurZ B colOff ⟨rowOff, hr⟩ := by
  constructor
  · rintro ⟨hrank, hv0, hw0⟩; by_cases hrow : rowOff ∈ Submodule.span F (Set.range B.row)
    · by_cases hcol : colOff ∈ Submodule.span F (Set.range B.col)
      · exact ⟨hcol, hrow, (extMat_mem_both_spec B hcol hrow z).2.1.mp hrank⟩
      · obtain ⟨_, v, hv, hne⟩ := extMat_rank_ker_of_mem_rowSpan_not_colSpan B hrow hcol z
        exact absurd (hv0 v hv) hne
    · by_cases hcol : colOff ∈ Submodule.span F (Set.range B.col)
      · obtain ⟨_, w, hw, hne⟩ := extMat_rank_ker_of_not_rowSpan_mem_colSpan B hrow hcol z
        exact absurd (hw0 w hw) hne
      · have h := extMat_rank_of_not_rowSpan_not_colSpan B hrow hcol z; omega
  · rintro ⟨hcol, hrow, hz⟩
    have h := extMat_mem_both_spec B hcol hrow z; exact ⟨h.2.1.mpr hz, h.2.2 hz⟩

private theorem extMat_rank_add_one_ker_ne_iff {F : Type*} [Field F] {t' s' : ℕ}
    (B : Matrix (Fin t') (Fin s') F) (colOff : Fin t' → F) (rowOff : Fin s' → F) (z : F) :
    ((extMat B colOff rowOff z).rank = B.rank + 1 ∧
      ((∃ v, (extMat B colOff rowOff z)ᵀ *ᵥ v = 0 ∧ v (Sum.inr ()) ≠ 0) ∨
       (∃ w, extMat B colOff rowOff z *ᵥ w = 0 ∧ w (Sum.inr ()) ≠ 0))) ↔
      (colOff ∉ Submodule.span F (Set.range B.col) ∧
          rowOff ∈ Submodule.span F (Set.range B.row)) ∨
        (colOff ∈ Submodule.span F (Set.range B.col) ∧
          rowOff ∉ Submodule.span F (Set.range B.row)) := by
  constructor
  · rintro ⟨hrank, hker⟩; by_cases hrow : rowOff ∈ Submodule.span F (Set.range B.row)
    · by_cases hcol : colOff ∈ Submodule.span F (Set.range B.col)
      · have h := extMat_mem_both_spec B hcol hrow z
        obtain ⟨hv0, hw0⟩ := h.2.2 (h.2.1.mp hrank)
        rcases hker with ⟨v, hv, hne⟩ | ⟨w, hw, hne⟩
        exacts [absurd (hv0 v hv) hne, absurd (hw0 w hw) hne]
      · exact Or.inl ⟨hcol, hrow⟩
    · by_cases hcol : colOff ∈ Submodule.span F (Set.range B.col)
      · exact Or.inr ⟨hcol, hrow⟩
      · have h := extMat_rank_of_not_rowSpan_not_colSpan B hrow hcol z; omega
  · rintro (⟨hcol, hrow⟩ | ⟨hcol, hrow⟩)
    · obtain ⟨hrank, hv⟩ := extMat_rank_ker_of_mem_rowSpan_not_colSpan B hrow hcol z
      exact ⟨hrank, Or.inl hv⟩
    · obtain ⟨hrank, hw⟩ := extMat_rank_ker_of_not_rowSpan_mem_colSpan B hrow hcol z
      exact ⟨hrank, Or.inr hw⟩

private theorem extMat_rank_add_two_iff {F : Type*} [Field F] {t' s' : ℕ}
    (B : Matrix (Fin t') (Fin s') F) (colOff : Fin t' → F) (rowOff : Fin s' → F) (z : F) :
    (extMat B colOff rowOff z).rank = B.rank + 2 ↔
      colOff ∉ Submodule.span F (Set.range B.col) ∧
        rowOff ∉ Submodule.span F (Set.range B.row) := by
  refine ⟨fun hrank ↦ ?_, fun ⟨hcol, hrow⟩ ↦ extMat_rank_of_not_rowSpan_not_colSpan B hrow hcol z⟩
  by_cases hrow : rowOff ∈ Submodule.span F (Set.range B.row)
  · by_cases hcol : colOff ∈ Submodule.span F (Set.range B.col)
    · have h := extMat_mem_both_spec B hcol hrow z
      by_cases hz : z = schurZ B colOff ⟨rowOff, hrow⟩
      · have h0 := h.1.mpr hz; omega
      · have h1 := h.2.1.mpr hz; omega
    · have h := (extMat_rank_ker_of_mem_rowSpan_not_colSpan B hrow hcol z).1; omega
  · by_cases hcol : colOff ∈ Submodule.span F (Set.range B.col)
    · have h := (extMat_rank_ker_of_not_rowSpan_mem_colSpan B hrow hcol z).1; omega
    · exact ⟨hcol, hrow⟩

/-- Equivalence `Fin (t - 1) ⊕ Unit ≃ Fin t` pairing `skipFin ht i` with the omitted index `i`
(when `1 ≤ t`). -/
noncomputable def skipComplementEquiv {t : ℕ} (ht : 1 ≤ t) (i : Fin t) :
    Fin (t - 1) ⊕ Unit ≃ Fin t :=
  let toFun : Fin (t - 1) ⊕ Unit → Fin t := Sum.elim (skipFin ht i) fun _ ↦ i
  have hinj : Function.Injective toFun := by
    intro x y hxy; rcases x with k₁ | u₁ <;> rcases y with k₂ | u₂
    · exact congrArg Sum.inl ((skipFin ht i).injective hxy)
    · exact absurd hxy (skipFin_ne ht i k₁)
    · exact absurd hxy.symm (skipFin_ne ht i k₂)
    · rfl
  Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).mpr
    ⟨hinj, by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega⟩)

@[simp] theorem skipComplementEquiv_inl {t : ℕ} (ht : 1 ≤ t) (i : Fin t) (k' : Fin (t - 1)) :
    skipComplementEquiv ht i (Sum.inl k') = skipFin ht i k' := by rfl

@[simp] theorem skipComplementEquiv_inr {t : ℕ} (ht : 1 ≤ t) (i : Fin t) (u : Unit) :
    skipComplementEquiv ht i (Sum.inr u) = i := by rfl

private theorem skipComplementEquiv_symm_skipFin {t : ℕ} (ht : 1 ≤ t) (i : Fin t)
    (k' : Fin (t - 1)) : (skipComplementEquiv ht i).symm (skipFin ht i k') = Sum.inl k' :=
  (skipComplementEquiv ht i).injective (by simp)

private theorem skipComplementEquiv_symm_self {t : ℕ} (ht : 1 ≤ t) (i : Fin t) :
    (skipComplementEquiv ht i).symm i = Sum.inr () :=
  (skipComplementEquiv ht i).injective (by simp)

private theorem extMat_eq_submatrix {F : Type*} {t s : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s)
    (i : Fin t) (j : Fin s) (C : Matrix (Fin t) (Fin s) F) :
    extMat (C.submatrix (skipFin ht i) (skipFin hs j)) (fun k' ↦ C (skipFin ht i k') j)
        (fun l' ↦ C i (skipFin hs j l')) (C i j) =
      C.submatrix (skipComplementEquiv ht i) (skipComplementEquiv hs j) := by
  ext r c; rcases r with k' | u₁ <;> rcases c with l' | u₂ <;> simp

private noncomputable def skipRowColFiberEquiv {F : Type*} {t s : ℕ} (ht : 1 ≤ t)
    (hs : 1 ≤ s) (i : Fin t) (j : Fin s) (B : Matrix (Fin (t - 1)) (Fin (s - 1)) F)
    (P : Matrix (Fin t) (Fin s) F → Prop)
    (Q : (Fin (t - 1) → F) × (Fin (s - 1) → F) × F → Prop)
    (hiff : ∀ C : Matrix (Fin t) (Fin s) F,
      C.submatrix (skipFin ht i) (skipFin hs j) = B →
      (P C ↔ Q (fun k' ↦ C (skipFin ht i k') j, fun l' ↦ C i (skipFin hs j l'), C i j))) :
    { C : Matrix (Fin t) (Fin s) F // C.submatrix (skipFin ht i) (skipFin hs j) = B ∧ P C } ≃
      { x : (Fin (t - 1) → F) × (Fin (s - 1) → F) × F // Q x } :=
  let eR := skipComplementEquiv ht i
  let eC := skipComplementEquiv hs j
  { toFun C := ⟨(fun k' ↦ C.1 (skipFin ht i k') j, fun l' ↦ C.1 i (skipFin hs j l'), C.1 i j),
      (hiff C.1 C.2.1).mp C.2.2⟩
    invFun x := ⟨(extMat B x.1.1 x.1.2.1 x.1.2.2).submatrix eR.symm eC.symm, by
      have hk (k') : eR.symm (skipFin ht i k') = Sum.inl k' := skipComplementEquiv_symm_skipFin ..
      have hl (l') : eC.symm (skipFin hs j l') = Sum.inl l' := skipComplementEquiv_symm_skipFin ..
      have hi : eR.symm i = Sum.inr () := skipComplementEquiv_symm_self ht i
      have hj : eC.symm j = Sum.inr () := skipComplementEquiv_symm_self hs j
      have hsub : ((extMat B x.1.1 x.1.2.1 x.1.2.2).submatrix eR.symm eC.symm).submatrix
          (skipFin ht i) (skipFin hs j) = B := by ext k' l'; simp [hk, hl]
      refine ⟨hsub, (hiff _ hsub).mpr ?_⟩; simpa [hk, hl, hi, hj] using x.2⟩
    left_inv C := by
      apply Subtype.ext; ext a b; dsimp only
      have hext := extMat_eq_submatrix ht hs i j C.1; rw [C.2.1] at hext
      rw [hext, Matrix.submatrix_apply, Matrix.submatrix_apply, eR.apply_symm_apply,
        eC.apply_symm_apply]
    right_inv x := by
      apply Subtype.ext
      simp [eR, eC, skipComplementEquiv_symm_skipFin, skipComplementEquiv_symm_self] }

private theorem mulVec_submatrix_eq_zero_iff {F α β γ δ : Type*} [Field F]
    [Fintype β] [Fintype δ] (C : Matrix α β F) (e₁ : γ ≃ α) (e₂ : δ ≃ β) (w : β → F) :
    C *ᵥ w = 0 ↔ C.submatrix e₁ e₂ *ᵥ (w ∘ e₂) = 0 := by
  have hrow (r : γ) : (C *ᵥ w) (e₁ r) = (C.submatrix e₁ e₂ *ᵥ (w ∘ e₂)) r := by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
    exact (Fintype.sum_equiv e₂ (fun c ↦ C (e₁ r) (e₂ c) * w (e₂ c))
      (fun l ↦ C (e₁ r) l * w l) fun _ ↦ rfl).symm
  constructor <;> intro hw
  · ext r; rw [← hrow r, hw]; rfl
  · ext k; obtain ⟨r, rfl⟩ := e₁.surjective k; rw [hrow r, hw]; rfl

private theorem submatrix_skip_rank_ker_iff {F : Type*} [Field F] {t s : ℕ} (ht : 1 ≤ t)
    (hs : 1 ≤ s) (i : Fin t) (j : Fin s) (B : Matrix (Fin (t - 1)) (Fin (s - 1)) F)
    (C : Matrix (Fin t) (Fin s) F) (hC : C.submatrix (skipFin ht i) (skipFin hs j) = B) :
    let M := extMat B (fun k' ↦ C (skipFin ht i k') j) (fun l' ↦ C i (skipFin hs j l')) (C i j)
    (C.rank = M.rank) ∧
      ((∀ v : Fin t → F, Cᵀ *ᵥ v = 0 → v i = 0) ↔
        (∀ v : Fin (t - 1) ⊕ Unit → F, Mᵀ *ᵥ v = 0 → v (Sum.inr ()) = 0)) ∧
      ((∀ w : Fin s → F, C *ᵥ w = 0 → w j = 0) ↔
        (∀ w : Fin (s - 1) ⊕ Unit → F, M *ᵥ w = 0 → w (Sum.inr ()) = 0)) := by
  let eR := skipComplementEquiv ht i
  let eC := skipComplementEquiv hs j
  let M := extMat B (fun k' ↦ C (skipFin ht i k') j) (fun l' ↦ C i (skipFin hs j l')) (C i j)
  have hsub : M = C.submatrix eR eC := by have h := extMat_eq_submatrix ht hs i j C; rwa [hC] at h
  have hkerV (v : Fin t → F) : Cᵀ *ᵥ v = 0 ↔ Mᵀ *ᵥ (v ∘ eR) = 0 := by
    rw [hsub]; exact mulVec_submatrix_eq_zero_iff Cᵀ eC eR v
  have hkerW (w : Fin s → F) : C *ᵥ w = 0 ↔ M *ᵥ (w ∘ eC) = 0 := by
    rw [hsub]; exact mulVec_submatrix_eq_zero_iff C eR eC w
  have hi : eR.symm i = Sum.inr () := skipComplementEquiv_symm_self ht i
  have hj : eC.symm j = Sum.inr () := skipComplementEquiv_symm_self hs j
  refine ⟨by change C.rank = M.rank; rw [hsub, Matrix.rank_submatrix C eR eC],
    ⟨fun h v' hv' ↦ ?_, fun h v hv ↦ h (v ∘ eR) ((hkerV v).mp hv)⟩,
    ⟨fun h w' hw' ↦ ?_, fun h w hw ↦ h (w ∘ eC) ((hkerW w).mp hw)⟩⟩
  · simpa [hi] using
      h (v' ∘ eR.symm) ((hkerV (v' ∘ eR.symm)).mpr (by simpa [Function.comp_def] using hv'))
  · simpa [hj] using
      h (w' ∘ eC.symm) ((hkerW (w' ∘ eC.symm)).mpr (by simpa [Function.comp_def] using hw'))

private theorem natCard_rowSpan_colSpan (p : ℕ) [Fact p.Prime] {t' s' : ℕ}
    (B : Matrix (Fin t') (Fin s') (ZMod p)) :
    Nat.card ↥(Submodule.span (ZMod p) (Set.range B.row)) = p ^ B.rank ∧
      Nat.card ↥(Submodule.span (ZMod p) (Set.range B.col)) = p ^ B.rank ∧
      Nat.card { r : Fin s' → ZMod p // r ∉ Submodule.span (ZMod p) (Set.range B.row) } =
        p ^ B.rank * (p ^ (s' - B.rank) - 1) ∧
      Nat.card { c : Fin t' → ZMod p // c ∉ Submodule.span (ZMod p) (Set.range B.col) } =
        p ^ B.rank * (p ^ (t' - B.rank) - 1) := by
  classical
  let R := Submodule.span (ZMod p) (Set.range B.row)
  let Col := Submodule.span (ZMod p) (Set.range B.col)
  have hR : Nat.card ↥R = p ^ B.rank := by
    rw [natCard_zmod_eq_pow_finrank p ↥R, ← Matrix.rank_eq_finrank_span_row B]
  have hCol : Nat.card ↥Col = p ^ B.rank := by
    have hCeq : Col = Submodule.span (ZMod p) (Set.range Bᵀ.row) := rfl
    rw [hCeq, natCard_zmod_eq_pow_finrank p _, ← Matrix.rank_eq_finrank_span_row Bᵀ,
      Matrix.rank_transpose]
  have hR_le : B.rank ≤ s' := by simpa [Fintype.card_fin] using B.rank_le_width
  have hC_le : B.rank ≤ t' := by
    have h := Bᵀ.rank_le_width; rw [Matrix.rank_transpose] at h; simpa [Fintype.card_fin] using h
  refine ⟨hR, hCol, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun r ↦ r ∈ R), Fintype.card_fun,
      Fintype.card_fin, ZMod.card, ← Nat.card_eq_fintype_card, hR,
      Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le hR_le]
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun c ↦ c ∈ Col), Fintype.card_fun,
      Fintype.card_fin, ZMod.card, ← Nat.card_eq_fintype_card, hCol,
      Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le hC_le]

private theorem natCard_matrix_skipRowCol_of_extMat (p : ℕ) [Fact p.Prime] {t s : ℕ}
    (ht : 1 ≤ t) (hs : 1 ≤ s) (i : Fin t) (j : Fin s) (n : ℕ) (hn : n ≤ t - 1)
    (P : Matrix (Fin t) (Fin s) (ZMod p) → Prop)
    (Q : Matrix (Fin (t - 1)) (Fin (s - 1)) (ZMod p) →
      (Fin (t - 1) → ZMod p) × (Fin (s - 1) → ZMod p) × ZMod p → Prop) (c : ℕ)
    (hiff : ∀ B : Matrix (Fin (t - 1)) (Fin (s - 1)) (ZMod p), B.rank = n →
      ∀ C : Matrix (Fin t) (Fin s) (ZMod p), C.submatrix (skipFin ht i) (skipFin hs j) = B →
      (P C ↔ Q B (fun k' ↦ C (skipFin ht i k') j, fun l' ↦ C i (skipFin hs j l'), C i j)))
    (hcard : ∀ B : Matrix (Fin (t - 1)) (Fin (s - 1)) (ZMod p), B.rank = n →
      Nat.card { x // Q B x } = c) :
    Nat.card { C : Matrix (Fin t) (Fin s) (ZMod p) //
        (C.submatrix (skipFin ht i) (skipFin hs j)).rank = n ∧ P C } =
      c * Z p (t - 1) (s - 1) n := by
  rw [natCard_submatrix_rank_pred_fiber
    (fun C : Matrix (Fin t) (Fin s) (ZMod p) ↦ C.submatrix (skipFin ht i) (skipFin hs j))
    Matrix.rank P n c fun B hB ↦ ?_, ← Z_eq_natCard_rank p (t - 1) (s - 1) n hn]
  rw [Nat.card_congr (skipRowColFiberEquiv ht hs i j B P (Q B) (hiff B hB))]
  exact hcard B hB

/-- Count of `t × s` matrices over `ZMod p` whose `(i, j)`-deleted submatrix has rank `n` and
whose total rank is `n` (when `1 ≤ t`, `1 ≤ s`, `n ≤ t - 1`):
`p ^ (2 * n) * Z p (t - 1) (s - 1) n`. -/
theorem natCard_matrix_skipRowCol_rank_eq (p : ℕ) [Fact p.Prime] {t s : ℕ} (ht : 1 ≤ t)
    (hs : 1 ≤ s) (i : Fin t) (j : Fin s) (n : ℕ) (hn : n ≤ t - 1) :
    Nat.card { C : Matrix (Fin t) (Fin s) (ZMod p) //
        (C.submatrix (skipFin ht i) (skipFin hs j)).rank = n ∧ C.rank = n } =
      p ^ (2 * n) * Z p (t - 1) (s - 1) n := by
  refine natCard_matrix_skipRowCol_of_extMat p ht hs i j n hn (fun C ↦ C.rank = n)
    (fun B x ↦ (extMat B x.1 x.2.1 x.2.2).rank = B.rank) (p ^ (2 * n))
    (fun B hB C hC ↦ by rw [(submatrix_skip_rank_ker_iff ht hs i j B C hC).1, hB])
    fun B hB ↦ ?_
  let e : { x : (Fin (t - 1) → ZMod p) × (Fin (s - 1) → ZMod p) × ZMod p //
          (extMat B x.1 x.2.1 x.2.2).rank = B.rank } ≃
        ↥(Submodule.span (ZMod p) (Set.range B.col)) ×
          ↥(Submodule.span (ZMod p) (Set.range B.row)) :=
    { toFun x := let h := (extMat_rank_eq_iff B x.1.1 x.1.2.1 x.1.2.2).mp x.2
        (⟨x.1.1, h.1⟩, ⟨x.1.2.1, h.2.1⟩)
      invFun y := ⟨(y.1.1, y.2.1, schurZ B y.1.1 y.2),
        (extMat_rank_eq_iff B y.1.1 y.2.1 (schurZ B y.1.1 y.2)).mpr ⟨y.1.2, y.2.2, rfl⟩⟩
      left_inv x := by
        obtain ⟨⟨c, r, z⟩, hx⟩ := x
        rcases (extMat_rank_eq_iff B c r z).mp hx with ⟨hc, hr, rfl⟩; rfl
      right_inv _ := rfl }
  have ⟨hR, hCol, _, _⟩ := natCard_rowSpan_colSpan p B
  rw [Nat.card_congr e, Nat.card_prod, hCol, hR, ← pow_add, ← two_mul, hB]

/-- Count of `t × s` matrices over `ZMod p` whose `(i, j)`-deleted submatrix has rank `n`, total
rank is `n + 1`, and whose left and right kernels both vanish at `i` and `j` respectively (when
`1 ≤ t`, `1 ≤ s`, `n ≤ t - 1`): `p ^ (2 * n) * (p - 1) * Z p (t - 1) (s - 1) n`. -/
theorem natCard_matrix_skipRowCol_rank_add_one_ker_zero (p : ℕ) [Fact p.Prime] {t s : ℕ}
    (ht : 1 ≤ t) (hs : 1 ≤ s) (i : Fin t) (j : Fin s) (n : ℕ) (hn : n ≤ t - 1) :
    Nat.card { C : Matrix (Fin t) (Fin s) (ZMod p) //
        (C.submatrix (skipFin ht i) (skipFin hs j)).rank = n ∧ C.rank = n + 1 ∧
        (∀ v : Fin t → ZMod p, Cᵀ *ᵥ v = 0 → v i = 0) ∧
        (∀ w : Fin s → ZMod p, C *ᵥ w = 0 → w j = 0) } =
      p ^ (2 * n) * (p - 1) * Z p (t - 1) (s - 1) n := by
  classical
  let Q : Matrix (Fin (t - 1)) (Fin (s - 1)) (ZMod p) →
      (Fin (t - 1) → ZMod p) × (Fin (s - 1) → ZMod p) × ZMod p → Prop := fun B x ↦
    (extMat B x.1 x.2.1 x.2.2).rank = B.rank + 1 ∧
      (∀ v, (extMat B x.1 x.2.1 x.2.2)ᵀ *ᵥ v = 0 → v (Sum.inr ()) = 0) ∧
      (∀ w, extMat B x.1 x.2.1 x.2.2 *ᵥ w = 0 → w (Sum.inr ()) = 0)
  refine natCard_matrix_skipRowCol_of_extMat p ht hs i j n hn
    (fun C ↦ C.rank = n + 1 ∧ (∀ v, Cᵀ *ᵥ v = 0 → v i = 0) ∧ (∀ w, C *ᵥ w = 0 → w j = 0))
    Q (p ^ (2 * n) * (p - 1)) ?_ fun B hB ↦ ?_
  · intro B hB C hC; have h := submatrix_skip_rank_ker_iff ht hs i j B C hC
    simp only [Q, h.1, h.2.1, h.2.2, hB]
  · let R := Submodule.span (ZMod p) (Set.range B.row)
    let Col := Submodule.span (ZMod p) (Set.range B.col)
    let e : { x // Q B x } ≃ Σ (y : ↥Col × ↥R), { z : ZMod p // z ≠ schurZ B y.1.1 y.2 } :=
      { toFun x := let h := (extMat_rank_add_one_ker_zero_iff B x.1.1 x.1.2.1 x.1.2.2).mp x.2
          ⟨(⟨x.1.1, h.1⟩, ⟨x.1.2.1, h.2.1⟩), ⟨x.1.2.2, h.2.2⟩⟩
        invFun p' := ⟨(p'.1.1.1, p'.1.2.1, p'.2.1),
          (extMat_rank_add_one_ker_zero_iff B p'.1.1.1 p'.1.2.1 p'.2.1).mpr
            ⟨p'.1.1.2, p'.1.2.2, p'.2.2⟩⟩
        left_inv x := by rcases x with ⟨⟨c, r, z⟩, hx⟩; rfl
        right_inv _ := rfl }
    have hfib (y : ↥Col × ↥R) : Nat.card { z : ZMod p // z ≠ schurZ B y.1.1 y.2 } = p - 1 := by
      rw [Nat.card_eq_fintype_card,
        Fintype.card_subtype_compl (fun z : ZMod p ↦ z = schurZ B y.1.1 y.2),
        Fintype.card_subtype_eq (schurZ B y.1.1 y.2), ZMod.card]
    have ⟨hR, hCol, _, _⟩ := natCard_rowSpan_colSpan p B
    rw [Nat.card_congr e, Nat.card_sigma]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      Nat.card_prod]
    dsimp only [Col, R]
    rw [hCol, hR, ← pow_add, ← two_mul, hB]

/-- Count of `t × s` matrices over `ZMod p` whose `(i, j)`-deleted submatrix has rank `n`, total
rank is `n + 1`, and at least one of the left or right kernels is nonzero at `i` or `j`
respectively (when `1 ≤ t`, `1 ≤ s`, `n ≤ t - 1`):
`p ^ (2 * n + 1) * ((p ^ (t - n - 1) - 1) + (p ^ (s - n - 1) - 1)) * Z p (t - 1) (s - 1) n`. -/
theorem natCard_matrix_skipRowCol_rank_add_one_ker_ne (p : ℕ) [Fact p.Prime] {t s : ℕ}
    (ht : 1 ≤ t) (hs : 1 ≤ s) (i : Fin t) (j : Fin s) (n : ℕ) (hn : n ≤ t - 1) :
    Nat.card { C : Matrix (Fin t) (Fin s) (ZMod p) //
        (C.submatrix (skipFin ht i) (skipFin hs j)).rank = n ∧ C.rank = n + 1 ∧
        ((∃ v : Fin t → ZMod p, Cᵀ *ᵥ v = 0 ∧ v i ≠ 0) ∨
         (∃ w : Fin s → ZMod p, C *ᵥ w = 0 ∧ w j ≠ 0)) } =
      p ^ (2 * n + 1) * ((p ^ (t - n - 1) - 1) + (p ^ (s - n - 1) - 1)) *
        Z p (t - 1) (s - 1) n := by
  classical
  let Q : Matrix (Fin (t - 1)) (Fin (s - 1)) (ZMod p) →
      (Fin (t - 1) → ZMod p) × (Fin (s - 1) → ZMod p) × ZMod p → Prop := fun B x ↦
    (extMat B x.1 x.2.1 x.2.2).rank = B.rank + 1 ∧
      ((∃ v, (extMat B x.1 x.2.1 x.2.2)ᵀ *ᵥ v = 0 ∧ v (Sum.inr ()) ≠ 0) ∨
       (∃ w, extMat B x.1 x.2.1 x.2.2 *ᵥ w = 0 ∧ w (Sum.inr ()) ≠ 0))
  refine natCard_matrix_skipRowCol_of_extMat p ht hs i j n hn
    (fun C ↦ C.rank = n + 1 ∧ ((∃ v, Cᵀ *ᵥ v = 0 ∧ v i ≠ 0) ∨ (∃ w, C *ᵥ w = 0 ∧ w j ≠ 0)))
    Q (p ^ (2 * n + 1) * ((p ^ (t - n - 1) - 1) + (p ^ (s - n - 1) - 1))) ?_ fun B hB ↦ ?_
  · intro B hB C hC; have h := submatrix_skip_rank_ker_iff ht hs i j B C hC
    have hv : (∃ v, Cᵀ *ᵥ v = 0 ∧ v i ≠ 0) ↔
        (∃ v, (extMat B (fun k' ↦ C (skipFin ht i k') j) (fun l' ↦ C i (skipFin hs j l'))
          (C i j))ᵀ *ᵥ v = 0 ∧ v (Sum.inr ()) ≠ 0) := by rw [← not_iff_not]; push Not; exact h.2.1
    have hw : (∃ w, C *ᵥ w = 0 ∧ w j ≠ 0) ↔
        (∃ w, extMat B (fun k' ↦ C (skipFin ht i k') j) (fun l' ↦ C i (skipFin hs j l'))
          (C i j) *ᵥ w = 0 ∧ w (Sum.inr ()) ≠ 0) := by rw [← not_iff_not]; push Not; exact h.2.2
    simp only [Q, h.1, hv, hw, hB]
  · let R := Submodule.span (ZMod p) (Set.range B.row)
    let Col := Submodule.span (ZMod p) (Set.range B.col)
    let e : { x // Q B x } ≃
        (({ c : Fin (t - 1) → ZMod p // c ∉ Col } × ↥R) ⊕
          (↥Col × { r : Fin (s - 1) → ZMod p // r ∉ R })) × ZMod p :=
      { toFun x :=
          if hc : x.1.1 ∈ Col then
            (Sum.inr (⟨x.1.1, hc⟩, ⟨x.1.2.1,
              ((extMat_rank_add_one_ker_ne_iff B x.1.1 x.1.2.1 x.1.2.2).mp x.2).elim
                (fun h ↦ absurd hc h.1) And.right⟩), x.1.2.2)
          else
            (Sum.inl (⟨x.1.1, hc⟩, ⟨x.1.2.1,
              ((extMat_rank_add_one_ker_ne_iff B x.1.1 x.1.2.1 x.1.2.2).mp x.2).elim
                And.right (fun h ↦ absurd h.1 hc)⟩), x.1.2.2)
        invFun
          | (Sum.inl (c, r), z) => ⟨(c.1, r.1, z),
              (extMat_rank_add_one_ker_ne_iff B c.1 r.1 z).mpr (Or.inl ⟨c.2, r.2⟩)⟩
          | (Sum.inr (c, r), z) => ⟨(c.1, r.1, z),
              (extMat_rank_add_one_ker_ne_iff B c.1 r.1 z).mpr (Or.inr ⟨c.2, r.2⟩)⟩
        left_inv x := by dsimp only; split_ifs <;> rfl
        right_inv
          | (Sum.inl (c, r), z) => by simp [c.2]
          | (Sum.inr (c, r), z) => by simp [c.2] }
    have ⟨hR, hCol, hRc, hCc⟩ := natCard_rowSpan_colSpan p B
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_sum, Nat.card_prod, Nat.card_prod,
      hCc, hR, hCol, hRc, Nat.card_eq_fintype_card, ZMod.card, hB,
      Nat.sub_right_comm t 1 n, Nat.sub_right_comm s 1 n, pow_succ]
    ring

/-- Count of `t × s` matrices over `ZMod p` whose `(i, j)`-deleted submatrix has rank `n` and
whose total rank is `n + 2` (when `1 ≤ t`, `1 ≤ s`, `n ≤ t - 1`):
`p ^ (2 * n + 1) * (p ^ (t - n - 1) - 1) * (p ^ (s - n - 1) - 1) * Z p (t - 1) (s - 1) n`. -/
theorem natCard_matrix_skipRowCol_rank_add_two (p : ℕ) [Fact p.Prime] {t s : ℕ} (ht : 1 ≤ t)
    (hs : 1 ≤ s) (i : Fin t) (j : Fin s) (n : ℕ) (hn : n ≤ t - 1) :
    Nat.card { C : Matrix (Fin t) (Fin s) (ZMod p) //
        (C.submatrix (skipFin ht i) (skipFin hs j)).rank = n ∧ C.rank = n + 2 } =
      p ^ (2 * n + 1) * (p ^ (t - n - 1) - 1) * (p ^ (s - n - 1) - 1) *
        Z p (t - 1) (s - 1) n := by
  refine natCard_matrix_skipRowCol_of_extMat p ht hs i j n hn (fun C ↦ C.rank = n + 2)
    (fun B x ↦ (extMat B x.1 x.2.1 x.2.2).rank = B.rank + 2)
    (p ^ (2 * n + 1) * (p ^ (t - n - 1) - 1) * (p ^ (s - n - 1) - 1))
    (fun B hB C hC ↦ by rw [(submatrix_skip_rank_ker_iff ht hs i j B C hC).1, hB]) fun B hB ↦ ?_
  let e : { x : (Fin (t - 1) → ZMod p) × (Fin (s - 1) → ZMod p) × ZMod p //
          (extMat B x.1 x.2.1 x.2.2).rank = B.rank + 2 } ≃
        ({ c : Fin (t - 1) → ZMod p // c ∉ Submodule.span (ZMod p) (Set.range B.col) } ×
          { r : Fin (s - 1) → ZMod p // r ∉ Submodule.span (ZMod p) (Set.range B.row) }) ×
          ZMod p :=
    { toFun x := let h := (extMat_rank_add_two_iff B x.1.1 x.1.2.1 x.1.2.2).mp x.2
        ((⟨x.1.1, h.1⟩, ⟨x.1.2.1, h.2⟩), x.1.2.2)
      invFun y := ⟨(y.1.1.1, y.1.2.1, y.2),
        (extMat_rank_add_two_iff B y.1.1.1 y.1.2.1 y.2).mpr ⟨y.1.1.2, y.1.2.2⟩⟩
      left_inv _ := rfl, right_inv _ := rfl }
  have ⟨_, _, hRc, hCc⟩ := natCard_rowSpan_colSpan p B
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, hCc, hRc, Nat.card_eq_fintype_card,
    ZMod.card, hB, Nat.sub_right_comm t 1 n, Nat.sub_right_comm s 1 n, pow_succ]
  ring

end RowColExtensions

end Papers.arxiv_2311_11049
