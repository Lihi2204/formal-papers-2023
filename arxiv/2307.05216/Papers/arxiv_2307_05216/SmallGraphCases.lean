module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilien Gadouleau, David C. Kutner,
   "Words fixing the kernel network and maximum independent sets in graphs", arXiv:2307.05216
   (v1), https://arxiv.org/abs/2307.05216. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05216.PathCycleDegreeTwo

import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Small-Graph Cases (`|V| ≤ 5`) and Hereditary Permis Checks

This module verifies permis existence for complements of paths and cycles on `5` vertices,
establishes hereditary permis existence for `4`- and `5`-vertex graphs via strict `Bool` kernel
evaluation, provides a general hereditary degree-`1` reduction, and proves `HasPermis` for all
graphs on at most `5` vertices.

## Main declarations

- `Papers.arxiv_2307_05216.hasPermis_pathGraph_compl_five`
- `Papers.arxiv_2307_05216.hasPermis_cycleGraph_compl_five`
- `Papers.arxiv_2307_05216.exists_hereditary_permis_four`
- `Papers.arxiv_2307_05216.exists_hereditary_permis_five_three`
- `Papers.arxiv_2307_05216.exists_hereditary_permis_five_four`
- `Papers.arxiv_2307_05216.hasPermis_of_exists_degree_one_hered`
- `Papers.arxiv_2307_05216.hasPermis_of_card_le_five`

## Source correspondence

- Section 4.1, Theorem 4(1): `n = 5` path and cycle complements,
  hereditary degree-`1` reductions, and `n ≤ 5` permis cases.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_05216

open SimpleGraph

/-! ### 1. Fast Strict-Bool Kernel Checkers (`n = 3, 4, 5`) and `n = 5` Complements -/

section SmallBoolCheckers

@[inline] private def slet {α : Type} (b : Bool) (f : Bool → α) : α :=
  match b with | false => f false | true => f true

@[inline] private def forallB (f : Bool → Bool) : Bool := f false && f true

private lemma slet_eq {α : Type} (b : Bool) (f : Bool → α) : slet b f = f b := by
  cases b <;> rfl

private lemma forallB_eq_true {f : Bool → Bool} : forallB f = true ↔ ∀ b : Bool, f b = true := by
  simp only [forallB, Bool.and_eq_true, Bool.forall_bool]

@[inline] private def checkP3 (e01 e02 e12 : Bool) : Bool :=
  forallB fun x1 ↦ forallB fun x2 ↦
  slet (!((e01 && x1) || (e02 && x2))) fun y0 ↦
  slet (!((e01 && y0) || (e12 && x2))) fun y1 ↦
  slet (!((e02 && y0) || (e12 && y1))) fun y2 ↦
  (y0 == !((e01 && y1) || (e02 && y2))) &&
  (y1 == !((e01 && y0) || (e12 && y2)))

@[inline] private def checkP4 (e01 e02 e03 e12 e13 e23 : Bool) : Bool :=
  forallB fun x1 ↦ forallB fun x2 ↦ forallB fun x3 ↦
  slet (!((e01 && x1) || (e02 && x2) || (e03 && x3))) fun y0 ↦
  slet (!((e01 && y0) || (e12 && x2) || (e13 && x3))) fun y1 ↦
  slet (!((e02 && y0) || (e12 && y1) || (e23 && x3))) fun y2 ↦
  slet (!((e03 && y0) || (e13 && y1) || (e23 && y2))) fun y3 ↦
  (y0 == !((e01 && y1) || (e02 && y2) || (e03 && y3))) &&
  (y1 == !((e01 && y0) || (e12 && y2) || (e13 && y3))) &&
  (y2 == !((e02 && y0) || (e12 && y1) || (e23 && y3)))

@[inline] private def checkP5 (e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool) : Bool :=
  forallB fun x1 ↦ forallB fun x2 ↦ forallB fun x3 ↦ forallB fun x4 ↦
  slet (!((e01 && x1) || (e02 && x2) || (e03 && x3) || (e04 && x4))) fun y0 ↦
  slet (!((e01 && y0) || (e12 && x2) || (e13 && x3) || (e14 && x4))) fun y1 ↦
  slet (!((e02 && y0) || (e12 && y1) || (e23 && x3) || (e24 && x4))) fun y2 ↦
  slet (!((e03 && y0) || (e13 && y1) || (e23 && y2) || (e34 && x4))) fun y3 ↦
  slet (!((e04 && y0) || (e14 && y1) || (e24 && y2) || (e34 && y3))) fun y4 ↦
  (y0 == !((e01 && y1) || (e02 && y2) || (e03 && y3) || (e04 && y4))) &&
  (y1 == !((e01 && y0) || (e12 && y2) || (e13 && y3) || (e14 && y4))) &&
  (y2 == !((e02 && y0) || (e12 && y1) || (e23 && y3) || (e24 && y4))) &&
  (y3 == !((e03 && y0) || (e13 && y1) || (e23 && y2) || (e34 && y4)))

private lemma kernelNet_fin_eq {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (x : Fin n → Bool) (v : Fin n) :
    kernelNet G x v = !((List.finRange n).any fun j ↦ decide (G.Adj v j) && x j) := by
  rw [Bool.eq_iff_iff, kernelNet_eq_true_iff]
  simp only [Bool.not_eq_true', List.any_eq_false, List.mem_finRange, Bool.and_eq_true,
    decide_eq_true_eq, not_and, forall_true_left, Bool.not_eq_true]

private lemma isPermis_of_checkP3 {G : SimpleGraph (Fin 3)} [DecidableRel G.Adj]
    (h : checkP3 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 1 2)) = true) :
    IsPermis G [0, 1, 2] := by
  refine ⟨⟨by decide, fun v ↦ by fin_cases v <;> decide⟩, fun x ↦ ?_⟩
  rw [mem_fixedPoints_iff]
  simp only [checkP3, forallB_eq_true, slet_eq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h0, h1⟩ := h (x 1) (x 2)
  have hk (z : Fin 3 → Bool) (v : Fin 3) :
      kernelNet G z v = !((List.finRange 3).any fun j ↦ decide (G.Adj v j) && z j) :=
    kernelNet_fin_eq z v
  have h10 : decide (G.Adj 1 0) = decide (G.Adj 0 1) := decide_eq_decide.mpr (G.adj_comm _ _)
  have h20 : decide (G.Adj 2 0) = decide (G.Adj 0 2) := decide_eq_decide.mpr (G.adj_comm _ _)
  have h21 : decide (G.Adj 2 1) = decide (G.Adj 1 2) := decide_eq_decide.mpr (G.adj_comm _ _)
  let x₁ := updateVertex (kernelNet G) 0 x
  let x₂ := updateVertex (kernelNet G) 1 x₁
  let x₃ := updateVertex (kernelNet G) 2 x₂
  have hx1_0 : x₁ 0 = !((decide (G.Adj 0 1) && x 1) || (decide (G.Adj 0 2) && x 2)) := by
    simp [x₁, updateVertex_self, hk, List.finRange_succ]
  have hx1_2 : x₁ 2 = x 2 := updateVertex_of_ne (kernelNet G) x (by decide)
  have hx2_0 : x₂ 0 = x₁ 0 := updateVertex_of_ne (kernelNet G) x₁ (by decide)
  have hx2_1 : x₂ 1 = !((decide (G.Adj 0 1) && x₁ 0) || (decide (G.Adj 1 2) && x 2)) := by
    simp [x₂, updateVertex_self, hk, List.finRange_succ, hx1_2, h10]
  have hx3_0 : x₃ 0 = x₁ 0 := by
    dsimp only [x₃]
    rw [updateVertex_of_ne (kernelNet G) x₂ (by decide), hx2_0]
  have hx3_1 : x₃ 1 = x₂ 1 := updateVertex_of_ne (kernelNet G) x₂ (by decide)
  have hx3_2 : x₃ 2 = !((decide (G.Adj 0 2) && x₁ 0) || (decide (G.Adj 1 2) && x₂ 1)) := by
    simp [x₃, updateVertex_self, hk, List.finRange_succ, hx2_0, h20, h21]
  have hy : updateWord (kernelNet G) [0, 1, 2] x = x₃ := rfl
  rw [hy]
  funext v
  fin_cases v
  · simpa [hk, List.finRange_succ, hx3_0, hx3_1, hx3_2, hx1_0, hx2_1] using h0.symm
  · simpa [hk, List.finRange_succ, hx3_0, hx3_1, hx3_2, h10, hx1_0, hx2_1] using h1.symm
  · simp [hk, List.finRange_succ, hx3_0, hx3_1, hx3_2, h20, h21]

private lemma adj_symm_fin4 (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] :
    decide (G.Adj 1 0) = decide (G.Adj 0 1) ∧
    decide (G.Adj 2 0) = decide (G.Adj 0 2) ∧
    decide (G.Adj 2 1) = decide (G.Adj 1 2) ∧
    decide (G.Adj 3 0) = decide (G.Adj 0 3) ∧
    decide (G.Adj 3 1) = decide (G.Adj 1 3) ∧
    decide (G.Adj 3 2) = decide (G.Adj 2 3) :=
  ⟨decide_eq_decide.mpr (G.adj_comm _ _), decide_eq_decide.mpr (G.adj_comm _ _),
   decide_eq_decide.mpr (G.adj_comm _ _), decide_eq_decide.mpr (G.adj_comm _ _),
   decide_eq_decide.mpr (G.adj_comm _ _), decide_eq_decide.mpr (G.adj_comm _ _)⟩

private lemma adj_symm_fin5 (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj] :
    decide (G.Adj 1 0) = decide (G.Adj 0 1) ∧
    decide (G.Adj 2 0) = decide (G.Adj 0 2) ∧
    decide (G.Adj 2 1) = decide (G.Adj 1 2) ∧
    decide (G.Adj 3 0) = decide (G.Adj 0 3) ∧
    decide (G.Adj 3 1) = decide (G.Adj 1 3) ∧
    decide (G.Adj 3 2) = decide (G.Adj 2 3) ∧
    decide (G.Adj 4 0) = decide (G.Adj 0 4) ∧
    decide (G.Adj 4 1) = decide (G.Adj 1 4) ∧
    decide (G.Adj 4 2) = decide (G.Adj 2 4) ∧
    decide (G.Adj 4 3) = decide (G.Adj 3 4) :=
  ⟨decide_eq_decide.mpr (G.adj_comm _ _), decide_eq_decide.mpr (G.adj_comm _ _),
   decide_eq_decide.mpr (G.adj_comm _ _), decide_eq_decide.mpr (G.adj_comm _ _),
   decide_eq_decide.mpr (G.adj_comm _ _), decide_eq_decide.mpr (G.adj_comm _ _),
   decide_eq_decide.mpr (G.adj_comm _ _), decide_eq_decide.mpr (G.adj_comm _ _),
   decide_eq_decide.mpr (G.adj_comm _ _), decide_eq_decide.mpr (G.adj_comm _ _)⟩

private lemma isPermis_of_checkP4 {G : SimpleGraph (Fin 4)} [DecidableRel G.Adj]
    (h : checkP4 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
      (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 2 3)) = true) :
    IsPermis G [0, 1, 2, 3] := by
  refine ⟨⟨by decide, fun v ↦ by fin_cases v <;> decide⟩, fun x ↦ ?_⟩
  rw [mem_fixedPoints_iff]
  simp only [checkP4, forallB_eq_true, slet_eq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h (x 1) (x 2) (x 3)
  have hk (z : Fin 4 → Bool) (v : Fin 4) :
      kernelNet G z v = !((List.finRange 4).any fun j ↦ decide (G.Adj v j) && z j) :=
    kernelNet_fin_eq z v
  obtain ⟨h10, h20, h21, h30, h31, h32⟩ := adj_symm_fin4 G
  let x₁ := updateVertex (kernelNet G) 0 x
  let x₂ := updateVertex (kernelNet G) 1 x₁
  let x₃ := updateVertex (kernelNet G) 2 x₂
  let x₄ := updateVertex (kernelNet G) 3 x₃
  have hx1_0 : x₁ 0 = !((decide (G.Adj 0 1) && x 1) || (decide (G.Adj 0 2) && x 2) ||
      (decide (G.Adj 0 3) && x 3)) := by
    simp [x₁, updateVertex_self, hk, List.finRange_succ, Bool.or_assoc]
  have hx1_2 : x₁ 2 = x 2 := updateVertex_of_ne (kernelNet G) x (by decide)
  have hx1_3 : x₁ 3 = x 3 := updateVertex_of_ne (kernelNet G) x (by decide)
  have hx2_0 : x₂ 0 = x₁ 0 := updateVertex_of_ne (kernelNet G) x₁ (by decide)
  have hx2_1 : x₂ 1 = !((decide (G.Adj 0 1) && x₁ 0) || (decide (G.Adj 1 2) && x 2) ||
      (decide (G.Adj 1 3) && x 3)) := by
    simp [x₂, updateVertex_self, hk, List.finRange_succ, hx1_2, hx1_3, h10, Bool.or_assoc]
  have hx2_3 : x₂ 3 = x 3 :=
    (updateVertex_of_ne (kernelNet G) (v := 1) (u := 3) x₁ (by decide)).trans hx1_3
  have hx3_0 : x₃ 0 = x₁ 0 :=
    (updateVertex_of_ne (kernelNet G) (v := 2) (u := 0) x₂ (by decide)).trans hx2_0
  have hx3_1 : x₃ 1 = x₂ 1 := updateVertex_of_ne (kernelNet G) x₂ (by decide)
  have hx3_2 : x₃ 2 = !((decide (G.Adj 0 2) && x₁ 0) || (decide (G.Adj 1 2) && x₂ 1) ||
      (decide (G.Adj 2 3) && x 3)) := by
    simp [x₃, updateVertex_self, hk, List.finRange_succ, hx2_0, hx2_3, h20, h21, Bool.or_assoc]
  have hx4_0 : x₄ 0 = x₁ 0 :=
    (updateVertex_of_ne (kernelNet G) (v := 3) (u := 0) x₃ (by decide)).trans hx3_0
  have hx4_1 : x₄ 1 = x₂ 1 :=
    (updateVertex_of_ne (kernelNet G) (v := 3) (u := 1) x₃ (by decide)).trans hx3_1
  have hx4_2 : x₄ 2 = x₃ 2 := updateVertex_of_ne (kernelNet G) x₃ (by decide)
  have hx4_3 : x₄ 3 = !((decide (G.Adj 0 3) && x₁ 0) || (decide (G.Adj 1 3) && x₂ 1) ||
      (decide (G.Adj 2 3) && x₃ 2)) := by
    simp [x₄, updateVertex_self, hk, List.finRange_succ, hx3_0, hx3_1, h30, h31, h32, Bool.or_assoc]
  have hy : updateWord (kernelNet G) [0, 1, 2, 3] x = x₄ := rfl
  rw [hy]
  funext v
  fin_cases v
  · simpa [hk, List.finRange_succ, hx4_0, hx4_1, hx4_2, hx4_3,
      hx1_0, hx2_1, hx3_2, Bool.or_assoc] using h0.symm
  · simpa [hk, List.finRange_succ, hx4_0, hx4_1, hx4_2, hx4_3, h10,
      hx1_0, hx2_1, hx3_2, Bool.or_assoc] using h1.symm
  · simpa [hk, List.finRange_succ, hx4_0, hx4_1, hx4_2, hx4_3, h20, h21,
      hx1_0, hx2_1, hx3_2, Bool.or_assoc] using h2.symm
  · simp [hk, List.finRange_succ, hx4_0, hx4_1, hx4_2, hx4_3, h30, h31, h32, Bool.or_assoc]

private lemma isPermis_of_checkP5 {G : SimpleGraph (Fin 5)} [DecidableRel G.Adj]
    (h : checkP5 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
      (decide (G.Adj 0 4)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 1 4))
      (decide (G.Adj 2 3)) (decide (G.Adj 2 4)) (decide (G.Adj 3 4)) = true) :
    IsPermis G [0, 1, 2, 3, 4] := by
  refine ⟨⟨by decide, fun v ↦ by fin_cases v <;> decide⟩, fun x ↦ ?_⟩
  rw [mem_fixedPoints_iff]
  simp only [checkP5, forallB_eq_true, slet_eq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h (x 1) (x 2) (x 3) (x 4)
  have hk (z : Fin 5 → Bool) (v : Fin 5) :
      kernelNet G z v = !((List.finRange 5).any fun j ↦ decide (G.Adj v j) && z j) :=
    kernelNet_fin_eq z v
  obtain ⟨h10, h20, h21, h30, h31, h32, h40, h41, h42, h43⟩ := adj_symm_fin5 G
  let x₁ := updateVertex (kernelNet G) 0 x
  let x₂ := updateVertex (kernelNet G) 1 x₁
  let x₃ := updateVertex (kernelNet G) 2 x₂
  let x₄ := updateVertex (kernelNet G) 3 x₃
  let x₅ := updateVertex (kernelNet G) 4 x₄
  have hx1_0 : x₁ 0 = !((decide (G.Adj 0 1) && x 1) || (decide (G.Adj 0 2) && x 2) ||
      (decide (G.Adj 0 3) && x 3) || (decide (G.Adj 0 4) && x 4)) := by
    simp [x₁, updateVertex_self, hk, List.finRange_succ, Bool.or_assoc]
  have hx1_2 : x₁ 2 = x 2 := updateVertex_of_ne (kernelNet G) x (by decide)
  have hx1_3 : x₁ 3 = x 3 := updateVertex_of_ne (kernelNet G) x (by decide)
  have hx1_4 : x₁ 4 = x 4 := updateVertex_of_ne (kernelNet G) x (by decide)
  have hx2_0 : x₂ 0 = x₁ 0 := updateVertex_of_ne (kernelNet G) x₁ (by decide)
  have hx2_1 : x₂ 1 = !((decide (G.Adj 0 1) && x₁ 0) || (decide (G.Adj 1 2) && x 2) ||
      (decide (G.Adj 1 3) && x 3) || (decide (G.Adj 1 4) && x 4)) := by
    simp [x₂, updateVertex_self, hk, List.finRange_succ, hx1_2, hx1_3, hx1_4, h10, Bool.or_assoc]
  have hx2_3 : x₂ 3 = x 3 :=
    (updateVertex_of_ne (kernelNet G) (v := 1) (u := 3) x₁ (by decide)).trans hx1_3
  have hx2_4 : x₂ 4 = x 4 :=
    (updateVertex_of_ne (kernelNet G) (v := 1) (u := 4) x₁ (by decide)).trans hx1_4
  have hx3_0 : x₃ 0 = x₁ 0 :=
    (updateVertex_of_ne (kernelNet G) (v := 2) (u := 0) x₂ (by decide)).trans hx2_0
  have hx3_1 : x₃ 1 = x₂ 1 := updateVertex_of_ne (kernelNet G) x₂ (by decide)
  have hx3_2 : x₃ 2 = !((decide (G.Adj 0 2) && x₁ 0) || (decide (G.Adj 1 2) && x₂ 1) ||
      (decide (G.Adj 2 3) && x 3) || (decide (G.Adj 2 4) && x 4)) := by
    simp [x₃, updateVertex_self, hk, List.finRange_succ, hx2_0, hx2_3, hx2_4, h20, h21,
      Bool.or_assoc]
  have hx3_4 : x₃ 4 = x 4 :=
    (updateVertex_of_ne (kernelNet G) (v := 2) (u := 4) x₂ (by decide)).trans hx2_4
  have hx4_0 : x₄ 0 = x₁ 0 :=
    (updateVertex_of_ne (kernelNet G) (v := 3) (u := 0) x₃ (by decide)).trans hx3_0
  have hx4_1 : x₄ 1 = x₂ 1 :=
    (updateVertex_of_ne (kernelNet G) (v := 3) (u := 1) x₃ (by decide)).trans hx3_1
  have hx4_2 : x₄ 2 = x₃ 2 := updateVertex_of_ne (kernelNet G) x₃ (by decide)
  have hx4_3 : x₄ 3 = !((decide (G.Adj 0 3) && x₁ 0) || (decide (G.Adj 1 3) && x₂ 1) ||
      (decide (G.Adj 2 3) && x₃ 2) || (decide (G.Adj 3 4) && x 4)) := by
    simp [x₄, updateVertex_self, hk, List.finRange_succ, hx3_0, hx3_1, hx3_4, h30, h31, h32,
      Bool.or_assoc]
  have hx5_0 : x₅ 0 = x₁ 0 :=
    (updateVertex_of_ne (kernelNet G) x₄ (by decide)).trans hx4_0
  have hx5_1 : x₅ 1 = x₂ 1 :=
    (updateVertex_of_ne (kernelNet G) x₄ (by decide)).trans hx4_1
  have hx5_2 : x₅ 2 = x₃ 2 :=
    (updateVertex_of_ne (kernelNet G) x₄ (by decide)).trans hx4_2
  have hx5_3 : x₅ 3 = x₄ 3 := updateVertex_of_ne (kernelNet G) x₄ (by decide)
  have hx5_4 : x₅ 4 = !((decide (G.Adj 0 4) && x₁ 0) || (decide (G.Adj 1 4) && x₂ 1) ||
      (decide (G.Adj 2 4) && x₃ 2) || (decide (G.Adj 3 4) && x₄ 3)) := by
    simp [x₅, updateVertex_self, hk, List.finRange_succ, hx4_0, hx4_1, hx4_2, h40, h41, h42, h43,
      Bool.or_assoc]
  have hy : updateWord (kernelNet G) [0, 1, 2, 3, 4] x = x₅ := rfl
  rw [hy]
  funext v
  fin_cases v
  · simpa [hk, List.finRange_succ, hx5_0, hx5_1, hx5_2, hx5_3, hx5_4,
      hx1_0, hx2_1, hx3_2, hx4_3, Bool.or_assoc] using h0.symm
  · simpa [hk, List.finRange_succ, hx5_0, hx5_1, hx5_2, hx5_3, hx5_4, h10,
      hx1_0, hx2_1, hx3_2, hx4_3, Bool.or_assoc] using h1.symm
  · simpa [hk, List.finRange_succ, hx5_0, hx5_1, hx5_2, hx5_3, hx5_4, h20, h21,
      hx1_0, hx2_1, hx3_2, hx4_3, Bool.or_assoc] using h2.symm
  · simpa [hk, List.finRange_succ, hx5_0, hx5_1, hx5_2, hx5_3, hx5_4, h30, h31, h32,
      hx1_0, hx2_1, hx3_2, hx4_3, Bool.or_assoc] using h3.symm
  · simp [hk, List.finRange_succ, hx5_0, hx5_1, hx5_2, hx5_3, hx5_4, h40, h41, h42, h43,
      Bool.or_assoc]

/-- The complement of the `5`-vertex path graph has a permis (`[0, 1, 2, 3, 4]`). -/
theorem hasPermis_pathGraph_compl_five : HasPermis (SimpleGraph.pathGraph 5)ᶜ := by
  refine ⟨[0, 1, 2, 3, 4], isPermis_of_checkP5 ?_⟩
  decide

/-- The complement of the `5`-vertex cycle graph has a permis (`[0, 1, 2, 3, 4]`). -/
theorem hasPermis_cycleGraph_compl_five : HasPermis (SimpleGraph.cycleGraph 5)ᶜ := by
  refine ⟨[0, 1, 2, 3, 4], isPermis_of_checkP5 ?_⟩
  decide

end SmallBoolCheckers

/-! ### 3. Hereditary Permis for `n = 4, 5`, Degree-1 Reduction, and `|V| ≤ 5` -/

section HereditaryAndFive

private def checkN4K3 : Bool :=
  forallB fun e01 ↦ forallB fun e02 ↦ forallB fun e03 ↦
  forallB fun e12 ↦ forallB fun e13 ↦ forallB fun e23 ↦
    (checkP4 e01 e02 e03 e12 e13 e23 && checkP3 e01 e02 e12) ||
    (checkP4 e12 e01 e13 e02 e23 e03 && checkP3 e12 e01 e02) ||
    (checkP4 e03 e13 e23 e01 e02 e12 && checkP3 e01 e02 e12) ||
    (checkP4 e13 e23 e03 e12 e01 e02 && checkP3 e12 e01 e02)

private def checkK3 : Bool :=
  forallB fun e01 ↦ forallB fun e02 ↦ forallB fun e03 ↦ forallB fun e04 ↦
  forallB fun e12 ↦ forallB fun e13 ↦ forallB fun e14 ↦
  forallB fun e23 ↦ forallB fun e24 ↦ forallB fun e34 ↦
    (checkP5 e34 e03 e13 e23 e04 e14 e24 e01 e02 e12 && checkP3 e01 e02 e12) ||
    (checkP5 e01 e13 e12 e14 e03 e02 e04 e23 e34 e24 && checkP3 e01 e12 e02) ||
    (checkP5 e02 e03 e01 e04 e23 e12 e24 e13 e34 e14 && checkP3 e02 e01 e12) ||
    (checkP5 e13 e23 e34 e03 e12 e14 e01 e24 e02 e04 && checkP3 e12 e01 e02) ||
    (checkP5 e12 e24 e23 e02 e14 e13 e01 e34 e04 e03 && checkP3 e12 e02 e01) ||
    (checkP5 e04 e01 e03 e02 e14 e34 e24 e13 e12 e23 && checkP3 e01 e02 e12) ||
    (checkP5 e02 e03 e04 e01 e23 e24 e12 e34 e13 e14 && checkP3 e02 e01 e12)

private def checkK4 : Bool :=
  forallB fun e01 ↦ forallB fun e02 ↦ forallB fun e03 ↦ forallB fun e04 ↦
  forallB fun e12 ↦ forallB fun e13 ↦ forallB fun e14 ↦
  forallB fun e23 ↦ forallB fun e24 ↦ forallB fun e34 ↦
    (checkP5 e04 e14 e24 e34 e01 e02 e03 e12 e13 e23 && checkP4 e01 e02 e03 e12 e13 e23) ||
    (checkP5 e13 e14 e01 e12 e34 e03 e23 e04 e24 e02 && checkP4 e13 e01 e12 e03 e23 e02) ||
    (checkP5 e03 e01 e04 e02 e13 e34 e23 e14 e12 e24 && checkP4 e03 e01 e02 e13 e23 e12) ||
    (checkP5 e01 e12 e13 e14 e02 e03 e04 e23 e24 e34 && checkP4 e01 e12 e13 e02 e03 e23) ||
    (checkP5 e12 e02 e23 e24 e01 e13 e14 e03 e04 e34 && checkP4 e12 e02 e23 e01 e13 e03) ||
    (checkP5 e23 e03 e13 e34 e02 e12 e24 e01 e04 e14 && checkP4 e23 e03 e13 e02 e12 e01) ||
    (checkP5 e01 e02 e04 e03 e12 e14 e13 e24 e23 e34 && checkP4 e01 e02 e03 e12 e13 e23)

private theorem thm_n4k3 : checkN4K3 = true := rfl
private theorem thm_k3 : checkK3 = true := rfl
private theorem thm_k4 : checkK4 = true := rfl

private lemma restrictWord_map_equiv {α β : Type*} (e : α ≃ β)
    (P : α → Prop) (Q : β → Prop) (hPQ : ∀ a, P a ↔ Q (e a))
    (eSub : {a : α // P a} ≃ {b : β // Q b}) (heSub : ∀ a ha, (eSub ⟨a, ha⟩).1 = e a) :
    ∀ w : List α,
      restrictWord {b : β | Q b} (w.map e) = (restrictWord {a : α | P a} w).map eSub
  | [] => by simp
  | a :: w => by
    by_cases ha : P a
    · have haS : a ∈ ({a : α | P a} : Set α) := ha
      have hqa : Q (e a) := (hPQ a).mp ha
      have hqaS : e a ∈ ({b : β | Q b} : Set β) := hqa
      rw [List.map_cons, restrictWord_cons_of_mem haS, restrictWord_cons_of_mem hqaS,
        List.map_cons, restrictWord_map_equiv e P Q hPQ eSub heSub w]
      congr 1
      exact Subtype.ext (heSub a ha).symm
    · have haS : a ∉ ({a : α | P a} : Set α) := ha
      have hqaS : e a ∉ ({b : β | Q b} : Set β) := fun h ↦ ha ((hPQ a).mpr h)
      rw [List.map_cons, restrictWord_cons_of_not_mem haS, restrictWord_cons_of_not_mem hqaS,
        restrictWord_map_equiv e P Q hPQ eSub heSub w]

private lemma hereditary_fin4_case {G : SimpleGraph (Fin 4)}
    (p : Fin 4 ≃ Fin 4) (q : Fin 3 ≃ Fin 3)
    (hp : IsPermis (G.comap p) [0, 1, 2, 3])
    (hq : IsPermis ((G.induce {i : Fin 4 | i.1 < 3}).comap
      (fun k : Fin 3 ↦ ⟨(q k).castSucc, (q k).isLt⟩)) [0, 1, 2])
    (hres : restrictWord ({i : Fin 4 | i.1 < 3} : Set (Fin 4))
        ([0, 1, 2, 3].map p) =
      [0, 1, 2].map (fun k : Fin 3 ↦ ⟨(q k).castSucc, (q k).isLt⟩)) :
    ∃ w : List (Fin 4), IsPermis G w ∧
      IsPermis (G.induce {i : Fin 4 | i.1 < 3})
        (restrictWord {i : Fin 4 | i.1 < 3} w) := by
  let e : G.comap p ≃g G := ⟨p, fun {_ _} ↦ Iff.rfl⟩
  let f : Fin 3 ≃ ({i : Fin 4 | i.1 < 3} : Set (Fin 4)) :=
    { toFun := fun k ↦ ⟨(q k).castSucc, (q k).isLt⟩
      invFun := fun s ↦ q.symm ⟨s.1.1, s.2⟩
      left_inv := fun k ↦ by simp
      right_inv := fun ⟨⟨k, hk⟩, _⟩ ↦ Subtype.ext (Fin.ext (by simp)) }
  let eB : (G.induce {i : Fin 4 | i.1 < 3}).comap
      (fun k : Fin 3 ↦ ⟨(q k).castSucc, (q k).isLt⟩) ≃g
      G.induce {i : Fin 4 | i.1 < 3} := ⟨f, fun {_ _} ↦ Iff.rfl⟩
  refine ⟨[0, 1, 2, 3].map p, (Iso.isPermis_map_iff e _).mpr hp, ?_⟩
  rw [hres]
  exact (Iso.isPermis_map_iff eB _).mpr hq

private lemma hereditary_fin5_k3_case {G : SimpleGraph (Fin 5)}
    (p : Fin 5 ≃ Fin 5) (q : Fin 3 ≃ Fin 3)
    (hp : IsPermis (G.comap p) [0, 1, 2, 3, 4])
    (hq : IsPermis ((G.induce {i : Fin 5 | i.1 < 3}).comap
      (fun k : Fin 3 ↦ ⟨Fin.castLE (by decide) (q k), by simp⟩)) [0, 1, 2])
    (hres : restrictWord ({i : Fin 5 | i.1 < 3} : Set (Fin 5))
        ([0, 1, 2, 3, 4].map p) =
      [0, 1, 2].map (fun k : Fin 3 ↦ ⟨Fin.castLE (by decide) (q k), by simp⟩)) :
    ∃ w : List (Fin 5), IsPermis G w ∧
      IsPermis (G.induce {i : Fin 5 | i.1 < 3})
        (restrictWord {i : Fin 5 | i.1 < 3} w) := by
  let e : G.comap p ≃g G := ⟨p, fun {_ _} ↦ Iff.rfl⟩
  let g : Fin 3 → ({i : Fin 5 | i.1 < 3} : Set (Fin 5)) :=
    fun k ↦ ⟨Fin.castLE (by decide) (q k), by simp⟩
  let f : Fin 3 ≃ ({i : Fin 5 | i.1 < 3} : Set (Fin 5)) :=
    { toFun := g
      invFun := fun s ↦ q.symm ⟨s.1.1, s.2⟩
      left_inv := fun k ↦ by simp [g]
      right_inv := fun ⟨⟨k, hk⟩, _⟩ ↦ Subtype.ext (Fin.ext (by simp [g])) }
  let eB : (G.induce {i : Fin 5 | i.1 < 3}).comap g ≃g G.induce {i : Fin 5 | i.1 < 3} :=
    ⟨f, fun {_ _} ↦ Iff.rfl⟩
  refine ⟨[0, 1, 2, 3, 4].map p, (Iso.isPermis_map_iff e _).mpr hp, ?_⟩
  rw [hres]
  exact (Iso.isPermis_map_iff eB _).mpr hq

private lemma hereditary_fin5_k4_case {G : SimpleGraph (Fin 5)}
    (p : Fin 5 ≃ Fin 5) (q : Fin 4 ≃ Fin 4)
    (hp : IsPermis (G.comap p) [0, 1, 2, 3, 4])
    (hq : IsPermis ((G.induce {i : Fin 5 | i.1 < 4}).comap
      (fun k : Fin 4 ↦ ⟨(q k).castSucc, (q k).isLt⟩)) [0, 1, 2, 3])
    (hres : restrictWord ({i : Fin 5 | i.1 < 4} : Set (Fin 5))
        ([0, 1, 2, 3, 4].map p) =
      [0, 1, 2, 3].map (fun k : Fin 4 ↦ ⟨(q k).castSucc, (q k).isLt⟩)) :
    ∃ w : List (Fin 5), IsPermis G w ∧
      IsPermis (G.induce {i : Fin 5 | i.1 < 4})
        (restrictWord {i : Fin 5 | i.1 < 4} w) := by
  let e : G.comap p ≃g G := ⟨p, fun {_ _} ↦ Iff.rfl⟩
  let f : Fin 4 ≃ ({i : Fin 5 | i.1 < 4} : Set (Fin 5)) :=
    { toFun := fun k ↦ ⟨(q k).castSucc, (q k).isLt⟩
      invFun := fun s ↦ q.symm ⟨s.1.1, s.2⟩
      left_inv := fun k ↦ by simp
      right_inv := fun ⟨⟨k, hk⟩, _⟩ ↦ Subtype.ext (Fin.ext (by simp)) }
  let eB : (G.induce {i : Fin 5 | i.1 < 4}).comap
      (fun k : Fin 4 ↦ ⟨(q k).castSucc, (q k).isLt⟩) ≃g
      G.induce {i : Fin 5 | i.1 < 4} := ⟨f, fun {_ _} ↦ Iff.rfl⟩
  refine ⟨[0, 1, 2, 3, 4].map p, (Iso.isPermis_map_iff e _).mpr hp, ?_⟩
  rw [hres]
  exact (Iso.isPermis_map_iff eB _).mpr hq

/-- Every simple graph on `Fin 4` has a permis whose restriction to `{0, 1, 2}` is also a
permis of the induced subgraph. -/
theorem exists_hereditary_permis_four (G : SimpleGraph (Fin 4)) :
    ∃ w : List (Fin 4), IsPermis G w ∧
      IsPermis (G.induce {i : Fin 4 | i.1 < 3})
        (restrictWord {i : Fin 4 | i.1 < 3} w) := by
  classical
  have hc := thm_n4k3
  simp only [checkN4K3, forallB_eq_true, Bool.or_eq_true, Bool.and_eq_true] at hc
  obtain ⟨h10, h20, h21, h30, h31, h32⟩ := adj_symm_fin4 G
  rcases hc (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
      (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 2 3)) with
    ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · let p : Fin 4 ≃ Fin 4 := Equiv.ofBijective ![0, 1, 2, 3] (by decide)
    let q : Fin 3 ≃ Fin 3 := Equiv.ofBijective ![0, 1, 2] (by decide)
    refine hereditary_fin4_case p q (isPermis_of_checkP4 ?_) (isPermis_of_checkP3 ?_) ?_
    · simpa [p, h10, h20, h21, h30, h31, h32] using h1
    · simpa [q, h10, h20, h21] using h2
    · simp [p, q, restrictWord_cons_of_mem, restrictWord_cons_of_not_mem]
  · let p : Fin 4 ≃ Fin 4 := Equiv.ofBijective ![1, 2, 0, 3] (by decide)
    let q : Fin 3 ≃ Fin 3 := Equiv.ofBijective ![1, 2, 0] (by decide)
    refine hereditary_fin4_case p q (isPermis_of_checkP4 ?_) (isPermis_of_checkP3 ?_) ?_
    · simpa [p, h10, h20, h21, h30, h31, h32] using h1
    · simpa [q, h10, h20, h21] using h2
    · simp [p, q, restrictWord_cons_of_mem, restrictWord_cons_of_not_mem]
  · let p : Fin 4 ≃ Fin 4 := Equiv.ofBijective ![3, 0, 1, 2] (by decide)
    let q : Fin 3 ≃ Fin 3 := Equiv.ofBijective ![0, 1, 2] (by decide)
    refine hereditary_fin4_case p q (isPermis_of_checkP4 ?_) (isPermis_of_checkP3 ?_) ?_
    · simpa [p, h10, h20, h21, h30, h31, h32] using h1
    · simpa [q, h10, h20, h21] using h2
    · simp [p, q, restrictWord_cons_of_mem, restrictWord_cons_of_not_mem]
  · let p : Fin 4 ≃ Fin 4 := Equiv.ofBijective ![3, 1, 2, 0] (by decide)
    let q : Fin 3 ≃ Fin 3 := Equiv.ofBijective ![1, 2, 0] (by decide)
    refine hereditary_fin4_case p q (isPermis_of_checkP4 ?_) (isPermis_of_checkP3 ?_) ?_
    · simpa [p, h10, h20, h21, h30, h31, h32] using h1
    · simpa [q, h10, h20, h21] using h2
    · simp [p, q, restrictWord_cons_of_mem, restrictWord_cons_of_not_mem]

/-- Every simple graph on `Fin 5` has a permis whose restriction to `{0, 1, 2}` is also a
permis of the induced subgraph. -/
theorem exists_hereditary_permis_five_three (G : SimpleGraph (Fin 5)) :
    ∃ w : List (Fin 5), IsPermis G w ∧
      IsPermis (G.induce {i : Fin 5 | i.1 < 3})
        (restrictWord {i : Fin 5 | i.1 < 3} w) := by
  classical
  have hc := thm_k3
  simp only [checkK3, forallB_eq_true, Bool.or_eq_true, Bool.and_eq_true] at hc
  obtain ⟨h10, h20, h21, h30, h31, h32, h40, h41, h42, h43⟩ := adj_symm_fin5 G
  rcases hc (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
      (decide (G.Adj 0 4)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 1 4))
      (decide (G.Adj 2 3)) (decide (G.Adj 2 4)) (decide (G.Adj 3 4)) with
    (((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · let p : Fin 5 ≃ Fin 5 := Equiv.ofBijective ![3, 4, 0, 1, 2] (by decide)
    let q : Fin 3 ≃ Fin 3 := Equiv.ofBijective ![0, 1, 2] (by decide)
    refine hereditary_fin5_k3_case p q (isPermis_of_checkP5 ?_) (isPermis_of_checkP3 ?_) ?_
    · simpa [p, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43] using h1
    · simpa [q, h10, h20, h21] using h2
    · simp [p, q, restrictWord_cons_of_mem, restrictWord_cons_of_not_mem]
  · let p : Fin 5 ≃ Fin 5 := Equiv.ofBijective ![1, 0, 3, 2, 4] (by decide)
    let q : Fin 3 ≃ Fin 3 := Equiv.ofBijective ![1, 0, 2] (by decide)
    refine hereditary_fin5_k3_case p q (isPermis_of_checkP5 ?_) (isPermis_of_checkP3 ?_) ?_
    · simpa [p, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43] using h1
    · simpa [q, h10, h20, h21] using h2
    · simp [p, q, restrictWord_cons_of_mem, restrictWord_cons_of_not_mem]
  · let p : Fin 5 ≃ Fin 5 := Equiv.ofBijective ![0, 2, 3, 1, 4] (by decide)
    let q : Fin 3 ≃ Fin 3 := Equiv.ofBijective ![0, 2, 1] (by decide)
    refine hereditary_fin5_k3_case p q (isPermis_of_checkP5 ?_) (isPermis_of_checkP3 ?_) ?_
    · simpa [p, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43] using h1
    · simpa [q, h10, h20, h21] using h2
    · simp [p, q, restrictWord_cons_of_mem, restrictWord_cons_of_not_mem]
  · let p : Fin 5 ≃ Fin 5 := Equiv.ofBijective ![3, 1, 2, 4, 0] (by decide)
    let q : Fin 3 ≃ Fin 3 := Equiv.ofBijective ![1, 2, 0] (by decide)
    refine hereditary_fin5_k3_case p q (isPermis_of_checkP5 ?_) (isPermis_of_checkP3 ?_) ?_
    · simpa [p, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43] using h1
    · simpa [q, h10, h20, h21] using h2
    · simp [p, q, restrictWord_cons_of_mem, restrictWord_cons_of_not_mem]
  · let p : Fin 5 ≃ Fin 5 := Equiv.ofBijective ![2, 1, 4, 3, 0] (by decide)
    let q : Fin 3 ≃ Fin 3 := Equiv.ofBijective ![2, 1, 0] (by decide)
    refine hereditary_fin5_k3_case p q (isPermis_of_checkP5 ?_) (isPermis_of_checkP3 ?_) ?_
    · simpa [p, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43] using h1
    · simpa [q, h10, h20, h21] using h2
    · simp [p, q, restrictWord_cons_of_mem, restrictWord_cons_of_not_mem]
  · let p : Fin 5 ≃ Fin 5 := Equiv.ofBijective ![0, 4, 1, 3, 2] (by decide)
    let q : Fin 3 ≃ Fin 3 := Equiv.ofBijective ![0, 1, 2] (by decide)
    refine hereditary_fin5_k3_case p q (isPermis_of_checkP5 ?_) (isPermis_of_checkP3 ?_) ?_
    · simpa [p, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43] using h1
    · simpa [q, h10, h20, h21] using h2
    · simp [p, q, restrictWord_cons_of_mem, restrictWord_cons_of_not_mem]
  · let p : Fin 5 ≃ Fin 5 := Equiv.ofBijective ![0, 2, 3, 4, 1] (by decide)
    let q : Fin 3 ≃ Fin 3 := Equiv.ofBijective ![0, 2, 1] (by decide)
    refine hereditary_fin5_k3_case p q (isPermis_of_checkP5 ?_) (isPermis_of_checkP3 ?_) ?_
    · simpa [p, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43] using h1
    · simpa [q, h10, h20, h21] using h2
    · simp [p, q, restrictWord_cons_of_mem, restrictWord_cons_of_not_mem]

/-- Every simple graph on `Fin 5` has a permis whose restriction to `{0, 1, 2, 3}` is also a
permis of the induced subgraph. -/
theorem exists_hereditary_permis_five_four (G : SimpleGraph (Fin 5)) :
    ∃ w : List (Fin 5), IsPermis G w ∧
      IsPermis (G.induce {i : Fin 5 | i.1 < 4})
        (restrictWord {i : Fin 5 | i.1 < 4} w) := by
  classical
  have hc := thm_k4
  simp only [checkK4, forallB_eq_true, Bool.or_eq_true, Bool.and_eq_true] at hc
  obtain ⟨h10, h20, h21, h30, h31, h32, h40, h41, h42, h43⟩ := adj_symm_fin5 G
  rcases hc (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
      (decide (G.Adj 0 4)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 1 4))
      (decide (G.Adj 2 3)) (decide (G.Adj 2 4)) (decide (G.Adj 3 4)) with
    (((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · let p : Fin 5 ≃ Fin 5 := Equiv.ofBijective ![4, 0, 1, 2, 3] (by decide)
    let q : Fin 4 ≃ Fin 4 := Equiv.ofBijective ![0, 1, 2, 3] (by decide)
    refine hereditary_fin5_k4_case p q (isPermis_of_checkP5 ?_) (isPermis_of_checkP4 ?_) ?_
    · simpa [p, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43] using h1
    · simpa [q, h10, h20, h21, h30, h31, h32] using h2
    · simp [p, q, restrictWord_cons_of_mem, restrictWord_cons_of_not_mem]
  · let p : Fin 5 ≃ Fin 5 := Equiv.ofBijective ![1, 3, 4, 0, 2] (by decide)
    let q : Fin 4 ≃ Fin 4 := Equiv.ofBijective ![1, 3, 0, 2] (by decide)
    refine hereditary_fin5_k4_case p q (isPermis_of_checkP5 ?_) (isPermis_of_checkP4 ?_) ?_
    · simpa [p, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43] using h1
    · simpa [q, h10, h20, h21, h30, h31, h32] using h2
    · simp [p, q, restrictWord_cons_of_mem, restrictWord_cons_of_not_mem]
  · let p : Fin 5 ≃ Fin 5 := Equiv.ofBijective ![0, 3, 1, 4, 2] (by decide)
    let q : Fin 4 ≃ Fin 4 := Equiv.ofBijective ![0, 3, 1, 2] (by decide)
    refine hereditary_fin5_k4_case p q (isPermis_of_checkP5 ?_) (isPermis_of_checkP4 ?_) ?_
    · simpa [p, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43] using h1
    · simpa [q, h10, h20, h21, h30, h31, h32] using h2
    · simp [p, q, restrictWord_cons_of_mem, restrictWord_cons_of_not_mem]
  · let p : Fin 5 ≃ Fin 5 := Equiv.ofBijective ![1, 0, 2, 3, 4] (by decide)
    let q : Fin 4 ≃ Fin 4 := Equiv.ofBijective ![1, 0, 2, 3] (by decide)
    refine hereditary_fin5_k4_case p q (isPermis_of_checkP5 ?_) (isPermis_of_checkP4 ?_) ?_
    · simpa [p, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43] using h1
    · simpa [q, h10, h20, h21, h30, h31, h32] using h2
    · simp [p, q, restrictWord_cons_of_mem, restrictWord_cons_of_not_mem]
  · let p : Fin 5 ≃ Fin 5 := Equiv.ofBijective ![2, 1, 0, 3, 4] (by decide)
    let q : Fin 4 ≃ Fin 4 := Equiv.ofBijective ![2, 1, 0, 3] (by decide)
    refine hereditary_fin5_k4_case p q (isPermis_of_checkP5 ?_) (isPermis_of_checkP4 ?_) ?_
    · simpa [p, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43] using h1
    · simpa [q, h10, h20, h21, h30, h31, h32] using h2
    · simp [p, q, restrictWord_cons_of_mem, restrictWord_cons_of_not_mem]
  · let p : Fin 5 ≃ Fin 5 := Equiv.ofBijective ![3, 2, 0, 1, 4] (by decide)
    let q : Fin 4 ≃ Fin 4 := Equiv.ofBijective ![3, 2, 0, 1] (by decide)
    refine hereditary_fin5_k4_case p q (isPermis_of_checkP5 ?_) (isPermis_of_checkP4 ?_) ?_
    · simpa [p, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43] using h1
    · simpa [q, h10, h20, h21, h30, h31, h32] using h2
    · simp [p, q, restrictWord_cons_of_mem, restrictWord_cons_of_not_mem]
  · let p : Fin 5 ≃ Fin 5 := Equiv.ofBijective ![0, 1, 2, 4, 3] (by decide)
    let q : Fin 4 ≃ Fin 4 := Equiv.ofBijective ![0, 1, 2, 3] (by decide)
    refine hereditary_fin5_k4_case p q (isPermis_of_checkP5 ?_) (isPermis_of_checkP4 ?_) ?_
    · simpa [p, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43] using h1
    · simpa [q, h10, h20, h21, h30, h31, h32] using h2
    · simp [p, q, restrictWord_cons_of_mem, restrictWord_cons_of_not_mem]

/-- Degree-1 reduction for finite graphs given hereditary permis on `Fintype.card V - 2` when the
non-neighbor set `B` has intermediate size `3 ≤ |B| < Fintype.card V - 2`. -/
theorem hasPermis_of_exists_degree_one_hered {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ : V} (hdeg : G.degree v₀ = 1)
    (ih : ∀ H : SimpleGraph (Fin (Fintype.card V - 2)), HasPermis H)
    (hhered : ∀ (k : ℕ), 3 ≤ k → k < Fintype.card V - 2 →
      ∀ H : SimpleGraph (Fin (Fintype.card V - 2)), ∃ w : List (Fin (Fintype.card V - 2)),
        IsPermis H w ∧ IsPermis (H.induce {i : Fin (Fintype.card V - 2) | i.1 < k})
          (restrictWord {i : Fin (Fintype.card V - 2) | i.1 < k} w)) :
    HasPermis G := by
  classical
  have hcard1 : (G.neighborFinset v₀).card = 1 := hdeg
  obtain ⟨v₁, hv₁_eq⟩ := Finset.card_eq_one.mp hcard1
  have hv₁_mem : v₁ ∈ G.neighborFinset v₀ := hv₁_eq ▸ Finset.mem_singleton_self v₁
  have hadj01 : G.Adj v₀ v₁ := (mem_neighborFinset G v₀ v₁).mp hv₁_mem
  have hv_ne : v₀ ≠ v₁ := G.ne_of_adj hadj01
  have hnb : ∀ w : V, G.Adj v₀ w ↔ w = v₁ := fun w ↦ by
    rw [← mem_neighborFinset G v₀ w, hv₁_eq, Finset.mem_singleton]
  let S : Set V := {v : V | v ≠ v₀ ∧ v ≠ v₁}
  let B : Set S := {s : S | ¬ G.Adj v₁ s.1}
  have hScard : Fintype.card S = Fintype.card V - 2 := by
    have hfin : (Finset.univ.filter (· ∈ S)).card = Fintype.card V - 2 := by
      have hset : Finset.univ.filter (· ∈ S) = (Finset.univ.erase v₀).erase v₁ := by
        ext v; simp [S, and_comm]
      have hv1_in : v₁ ∈ Finset.univ.erase v₀ :=
        Finset.mem_erase.mpr ⟨hv_ne.symm, Finset.mem_univ _⟩
      rw [hset, Finset.card_erase_of_mem hv1_in, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]
      omega
    simpa [Fintype.card_subtype] using hfin
  have ihSmall : HasPermis (G.induce S) := by
    let eS : S ≃ Fin (Fintype.card V - 2) := Fintype.equivFinOfCardEq hScard
    exact (Iso.hasPermis_iff ⟨eS, fun {_ _} ↦ by simp⟩).mpr
      (ih ((G.induce S).comap eS.symm))
  by_cases hB2 : Fintype.card B ≤ 2
  · obtain ⟨w', hw'⟩ := ihSmall
    have hcardB : Nat.card B ≤ 2 := by rw [Nat.card_eq_fintype_card]; exact hB2
    exact ⟨v₁ :: v₀ :: w'.map Subtype.val, isPermis_of_degree_one_hereditary hv_ne hnb w' hw'
      (isPermis_of_card_le_two hcardB _ (hw'.isPermutationWord.restrictWord B))⟩
  · by_cases hBall : Fintype.card B = Fintype.card S
    · have hBuniv : ∀ s : S, s ∈ B := by
        let f : B → S := Subtype.val
        have hbij : Function.Bijective f :=
          (Fintype.bijective_iff_injective_and_card f).mpr ⟨Subtype.val_injective, hBall⟩
        intro s
        obtain ⟨⟨b, hb⟩, rfl⟩ := hbij.2 s
        exact hb
      obtain ⟨w', hw'⟩ := ihSmall
      let eB : B ≃ S :=
        { toFun := Subtype.val
          invFun := fun s ↦ ⟨s, hBuniv s⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let eBIso : (G.induce S).induce B ≃g G.induce S := ⟨eB, fun {_ _} ↦ Iff.rfl⟩
      have hres : (restrictWord B w').map eB = w' := by
        clear hw'
        induction w' with
        | nil => simp
        | cons a l ih =>
          rw [restrictWord_cons_of_mem (hBuniv a), List.map_cons, ih]
          rfl
      have hw'B : IsPermis ((G.induce S).induce B) (restrictWord B w') := by
        rw [← Iso.isPermis_map_iff eBIso (restrictWord B w'),
          show (restrictWord B w').map eBIso = (restrictWord B w').map eB from rfl, hres]
        exact hw'
      exact ⟨v₁ :: v₀ :: w'.map Subtype.val,
        isPermis_of_degree_one_hereditary hv_ne hnb w' hw' hw'B⟩
    · let k := Fintype.card B
      have hB_le : k ≤ Fintype.card S :=
        Fintype.card_le_of_injective (Subtype.val : B → S) Subtype.val_injective
      have hk3 : 3 ≤ k := by omega
      have hk_lt : k < Fintype.card V - 2 := by omega
      let m := Fintype.card V - 2
      have hkm : k + (m - k) = m := Nat.add_sub_cancel' (by omega)
      let eB_fin : B ≃ Fin k := Fintype.equivFinOfCardEq rfl
      let eBc_fin : {s : S // s ∉ B} ≃ Fin (m - k) := by
        refine Fintype.equivFinOfCardEq ?_
        have hsum := Fintype.card_sum (α := B) (β := {s : S // s ∉ B})
        rw [Fintype.card_congr (Equiv.sumCompl (· ∈ B))] at hsum
        omega
      let eFin : Fin m ≃ S :=
        ((finCongr hkm).symm.trans finSumFinEquiv.symm).trans
          ((Equiv.sumCongr eB_fin.symm eBc_fin.symm).trans (Equiv.sumCompl (· ∈ B)))
      have heFin_mem : ∀ i : Fin m, i.1 < k ↔ eFin i ∈ B := by
        intro i
        by_cases hi : i.1 < k
        · constructor
          · intro _
            have hsum : finSumFinEquiv.symm ((finCongr hkm).symm i) = Sum.inl ⟨i.1, hi⟩ := by
              apply finSumFinEquiv.injective
              rw [Equiv.apply_symm_apply]
              ext
              simp only [finSumFinEquiv_apply_left, Fin.val_castAdd]
              rfl
            simp only [eFin, Equiv.trans_apply, hsum, Equiv.sumCongr_apply, Sum.map_inl,
              Equiv.sumCompl_apply_inl]
            exact (eB_fin.symm ⟨i.1, hi⟩).2
          · intro _; exact hi
        · constructor
          · intro h; exact absurd h hi
          · intro hmem
            exfalso
            have hik : i.1 - k < m - k := by dsimp [m] at *; omega
            have hsum : finSumFinEquiv.symm ((finCongr hkm).symm i) =
                Sum.inr ⟨i.1 - k, hik⟩ := by
              apply finSumFinEquiv.injective
              rw [Equiv.apply_symm_apply]
              ext
              simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]
              change i.1 = k + (i.1 - k)
              omega
            simp only [eFin, Equiv.trans_apply, hsum, Equiv.sumCongr_apply, Sum.map_inr,
              Equiv.sumCompl_apply_inr] at hmem
            exact (eBc_fin.symm ⟨i.1 - k, hik⟩).2 hmem
      let H' : SimpleGraph (Fin m) := (G.induce S).comap eFin
      obtain ⟨w0, hw0_perm, hw0_sub⟩ := hhered k hk3 hk_lt H'
      let eIso : H' ≃g G.induce S := ⟨eFin, fun {_ _} ↦ Iff.rfl⟩
      let eSub : {i : Fin m // i.1 < k} ≃ B :=
        { toFun := fun i ↦ ⟨eFin i.1, (heFin_mem i.1).mp i.2⟩
          invFun := fun b ↦ ⟨eFin.symm b.1, (heFin_mem _).mpr (by simp)⟩
          left_inv := fun i ↦ Subtype.ext (by simp)
          right_inv := fun b ↦ Subtype.ext (by simp) }
      let eSubIso : H'.induce {i : Fin m | i.1 < k} ≃g (G.induce S).induce B :=
        ⟨eSub, fun {_ _} ↦ Iff.rfl⟩
      have hres := restrictWord_map_equiv eFin (fun i : Fin m ↦ i.1 < k) (· ∈ B) heFin_mem
        eSub (fun _ _ ↦ rfl) w0
      have hw'_perm : IsPermis (G.induce S) (w0.map eFin) :=
        (Iso.isPermis_map_iff eIso w0).mpr hw0_perm
      have hw'_sub : IsPermis ((G.induce S).induce B) (restrictWord B (w0.map eFin)) := by
        rw [show B = {b | b ∈ B} from rfl, hres]
        exact (Iso.isPermis_map_iff eSubIso _).mpr hw0_sub
      exact ⟨v₁ :: v₀ :: (w0.map eFin).map Subtype.val,
        isPermis_of_degree_one_hereditary hv_ne hnb (w0.map eFin) hw'_perm hw'_sub⟩

private lemma hasPermis_fin_three (G : SimpleGraph (Fin 3)) : HasPermis G := by
  classical
  have ih : ∀ m < 3, ∀ H : SimpleGraph (Fin m), HasPermis H := fun m hm H ↦
    hasPermis_of_card_le_two (by simp [Nat.card_eq_fintype_card]; omega) H
  by_cases hdeg : ∀ v : Fin 3, 1 ≤ G.degree v
  · exact hasPermis_of_forall_card_sub_two_le_degree
      (by simpa [Fintype.card_fin] using hdeg) (by simpa [Fintype.card_fin] using ih)
  · push Not at hdeg
    obtain ⟨v₀, hv₀⟩ := hdeg
    obtain ⟨v₁, hv₁⟩ := Fintype.exists_ne_of_one_lt_card (by decide : 1 < Fintype.card (Fin 3)) v₀
    refine hasPermis_of_exists_disjoint_cut_ind (S := {v₀}) ⟨v₀, rfl⟩
      ⟨v₁, hv₁⟩ (fun u hu v _ hadj ↦ ?_) (by simpa [Fintype.card_fin] using ih)
    rw [show u = v₀ from hu] at hadj
    have hpos : 0 < G.degree v₀ :=
      Finset.card_pos.mpr ⟨v, (mem_neighborFinset G v₀ v).mpr hadj⟩
    omega

private lemma hasPermis_fin_four (G : SimpleGraph (Fin 4)) : HasPermis G := by
  classical
  have ih : ∀ m < 4, ∀ H : SimpleGraph (Fin m), HasPermis H := fun m hm H ↦ by
    by_cases hm2 : m ≤ 2
    · exact hasPermis_of_card_le_two (by simp [Nat.card_eq_fintype_card]; omega) H
    · obtain rfl : m = 3 := by omega
      exact hasPermis_fin_three H
  by_cases hdeg2 : ∀ v : Fin 4, 2 ≤ G.degree v
  · exact hasPermis_of_forall_card_sub_two_le_degree
      (by simpa [Fintype.card_fin] using hdeg2) (by simpa [Fintype.card_fin] using ih)
  · push Not at hdeg2
    obtain ⟨v₀, hv₀⟩ := hdeg2
    by_cases hv₀_zero : G.degree v₀ = 0
    · obtain ⟨v₁, hv₁⟩ := Fintype.exists_ne_of_one_lt_card (by decide : 1 < Fintype.card (Fin 4)) v₀
      refine hasPermis_of_exists_disjoint_cut_ind (S := {v₀}) ⟨v₀, rfl⟩ ⟨v₁, hv₁⟩
        (fun u hu v _ hadj ↦ ?_) (by simpa [Fintype.card_fin] using ih)
      rw [show u = v₀ from hu] at hadj
      have hpos : 0 < G.degree v₀ :=
        Finset.card_pos.mpr ⟨v, (mem_neighborFinset G v₀ v).mpr hadj⟩
      omega
    · have hdeg1 : G.degree v₀ = 1 := by omega
      exact hasPermis_of_exists_degree_one_hered hdeg1
        (fun H ↦ hasPermis_of_card_le_two (by simp [Nat.card_eq_fintype_card]) H)
        (fun k hk3 hk_lt _ ↦ by simp only [Fintype.card_fin] at hk_lt; omega)

private lemma hasPermis_fin_five (G : SimpleGraph (Fin 5)) : HasPermis G := by
  classical
  have ih : ∀ m < 5, ∀ H : SimpleGraph (Fin m), HasPermis H := fun m hm H ↦ by
    rcases (by omega : m ≤ 2 ∨ m = 3 ∨ m = 4) with hm2 | rfl | rfl
    · exact hasPermis_of_card_le_two (by simp [Nat.card_eq_fintype_card]; omega) H
    · exact hasPermis_fin_three H
    · exact hasPermis_fin_four H
  by_cases hdeg3 : ∀ v : Fin 5, 3 ≤ G.degree v
  · exact hasPermis_of_forall_card_sub_two_le_degree
      (by simpa [Fintype.card_fin] using hdeg3) (by simpa [Fintype.card_fin] using ih)
  · by_cases hdeg0 : ∃ v : Fin 5, G.degree v = 0
    · obtain ⟨v₀, hv₀_zero⟩ := hdeg0
      obtain ⟨v₁, hv₁⟩ := Fintype.exists_ne_of_one_lt_card (by decide : 1 < Fintype.card (Fin 5)) v₀
      refine hasPermis_of_exists_disjoint_cut_ind (S := {v₀}) ⟨v₀, rfl⟩ ⟨v₁, hv₁⟩
        (fun u hu v _ hadj ↦ ?_) (by simpa [Fintype.card_fin] using ih)
      rw [show u = v₀ from hu] at hadj
      have hpos : 0 < G.degree v₀ :=
        Finset.card_pos.mpr ⟨v, (mem_neighborFinset G v₀ v).mpr hadj⟩
      omega
    · by_cases hdeg1 : ∃ v : Fin 5, G.degree v = 1
      · obtain ⟨u₀, hu₀⟩ := hdeg1
        exact hasPermis_of_exists_degree_one_hered hu₀ (fun H ↦ hasPermis_fin_three H)
          (fun k hk3 hk_lt _ ↦ by simp only [Fintype.card_fin] at hk_lt; omega)
      · push Not at hdeg0 hdeg1
        by_cases hconn : Gᶜ.Connected
        · have hcdeg : ∀ v : Fin 5, Gᶜ.degree v ≤ 2 := fun v ↦ by
            have hsum := G.degree_compl v
            have h0 := hdeg0 v
            have h1 := hdeg1 v
            have hge2 : 2 ≤ G.degree v := by omega
            simp only [Fintype.card_fin] at hsum
            omega
          have hcc : Gᶜᶜ = G := compl_compl G
          rcases iso_pathGraph_or_cycleGraph_of_connected_degree_le_two
              (by decide : 3 ≤ Fintype.card (Fin 5)) hconn hcdeg with hpath | hcyc
          · obtain ⟨e⟩ := hpath
            rw [← hcc]
            exact (Iso.hasPermis_iff (Iso.complGraph e)).mpr hasPermis_pathGraph_compl_five
          · obtain ⟨e⟩ := hcyc
            rw [← hcc]
            exact (Iso.hasPermis_iff (Iso.complGraph e)).mpr hasPermis_cycleGraph_compl_five
        · exact hasPermis_of_not_connected_compl (by decide) hconn
            (by simpa [Fintype.card_fin] using ih)

/-- Every finite graph on at most `5` vertices has a permis. -/
theorem hasPermis_of_card_le_five {V : Type*} [Finite V] (hcard : Nat.card V ≤ 5)
    (G : SimpleGraph V) :
    HasPermis G := by
  classical
  cases nonempty_fintype V
  have hfc : Fintype.card V ≤ 5 := by simpa [Nat.card_eq_fintype_card] using hcard
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFinOfCardEq rfl
  let H : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  suffices HasPermis H from (Iso.hasPermis_iff ⟨e, fun {_ _} ↦ by simp [H]⟩).mpr this
  rcases (by omega : Fintype.card V ≤ 2 ∨ Fintype.card V = 3 ∨
      Fintype.card V = 4 ∨ Fintype.card V = 5) with hm2 | hm3 | hm4 | hm5
  · exact hasPermis_of_card_le_two (by simpa [Nat.card_eq_fintype_card] using hm2) H
  · let e' := finCongr hm3
    exact (Iso.hasPermis_iff ⟨e', fun {_ _} ↦ by simp⟩).mpr
      (hasPermis_fin_three (H.comap e'.symm))
  · let e' := finCongr hm4
    exact (Iso.hasPermis_iff ⟨e', fun {_ _} ↦ by simp⟩).mpr
      (hasPermis_fin_four (H.comap e'.symm))
  · let e' := finCongr hm5
    exact (Iso.hasPermis_iff ⟨e', fun {_ _} ↦ by simp⟩).mpr
      (hasPermis_fin_five (H.comap e'.symm))

end HereditaryAndFive

end Papers.arxiv_2307_05216
