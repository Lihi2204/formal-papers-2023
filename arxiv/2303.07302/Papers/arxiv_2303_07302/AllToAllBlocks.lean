module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothée Goubault de Brugière, Simon
   Martiel, "Shallower CNOT circuits on realistic quantum hardware", arXiv:2303.07302,
   https://arxiv.org/abs/2303.07302. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2303_07302.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2303_07302.AllToAllZeroing
import Papers.arxiv_2303_07302.BlockFramework
import Papers.arxiv_2303_07302.KutinLNN

/-!
# All-to-All Connectivity Between Larger Blocks (Section 4.3)

This module formalizes Section 4.3 (`main.tex:1088-1155`) for hardware consisting of `m` blocks of
`p` qubits arranged on a line with full connectivity within each block and between consecutive
blocks (`allToAllBlockLineGraph m p`).

## Main results

- `allToAll_solvesProblem1_linear` (**Property 1**, `main.tex:1108`):
  `SolvesProblem1 (⊤ : SimpleGraph (Fin p ⊕ Fin p)) (1 + p)`.
- `allToAll_solvesProblem1_improved` (**Property 2**, `main.tex:1117`):
  `SolvesProblem1 (⊤ : SimpleGraph (Fin p ⊕ Fin p)) (3 + p / 2 + Nat.clog 2 p)`.
- `allToAll_solvesProblem2_linear` (**Property 3**, `main.tex:1129`):
  `SolvesProblem2 (⊤ : SimpleGraph (Fin p ⊕ Fin p)) (2 + p)`.
- `allToAll_solvesProblem2_improved` (**Property 4**, `main.tex:1132`):
  `SolvesProblem2 (⊤ : SimpleGraph (Fin p ⊕ Fin p)) (4 + p / 2 + Nat.clog 2 p)`.
- `allToAll_blockLine_depth_linear` & `allToAll_blockLine_depth_linear_real` (**Theorem 2**,
  `main.tex:1141`): depth `≤ m * (2 * p + 3) + 2 * p + 6 = (2 + 3 / p) * n + 2 * p + 6`.
- `allToAll_blockLine_depth_improved` & `allToAll_blockLine_depth_improved_real` (**Theorem 3**,
  `main.tex:1149`): depth `≤ m * (7 + 2 * (p / 2) + 2 * Nat.clog 2 p) + 2 * p + 6
  ≤ (1 + 7 / p + 2 * ⌈log₂ p⌉ / p) * n + 2 * p + 6`.
-/

public section

namespace Papers.arxiv_2303_07302

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

/-! ### Parallel Pairwise Halving of Rank-2 Factors -/

private def pairList {α : Type*} : List α → List (α × α)
  | a :: b :: rest => (a, b) :: pairList rest
  | _ => []

private theorem pairList_length {α : Type*} (l : List α) :
    (pairList l).length = l.length / 2 := by
  match l with
  | [] => simp [pairList]
  | [_] => simp [pairList]
  | a :: b :: rest =>
    simp only [pairList, List.length_cons]
    rw [pairList_length rest]
    omega

private theorem pairList_mem {α : Type*} {l : List α} {a b : α}
    (h : (a, b) ∈ pairList l) : a ∈ l ∧ b ∈ l := by
  match l with
  | [] => simp [pairList] at h
  | [_] => simp [pairList] at h
  | x :: y :: rest =>
    simp only [pairList, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | hrest
    · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
    · rcases pairList_mem hrest with ⟨ha, hb⟩
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)⟩

private theorem pairList_ne_and_disjoint {α : Type*} {l : List α} (hn : l.Nodup) :
    (∀ e ∈ pairList l, e.1 ≠ e.2) ∧
    (pairList l).Pairwise (fun e₁ e₂ ↦ e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) := by
  match l with
  | [] => simp [pairList]
  | [_] => simp [pairList]
  | a :: b :: rest =>
    rw [List.nodup_cons] at hn
    rcases hn with ⟨ha_not, hn'⟩
    rw [List.nodup_cons] at hn'
    rcases hn' with ⟨hb_not, hrest⟩
    have hab : a ≠ b := fun h ↦ ha_not (h ▸ List.mem_cons_self ..)
    have ha_rest : a ∉ rest := fun h ↦ ha_not (List.mem_cons_of_mem _ h)
    obtain ⟨ih_ne, ih_pw⟩ := pairList_ne_and_disjoint hrest
    constructor
    · intro e he
      simp only [pairList, List.mem_cons] at he
      rcases he with rfl | h
      · exact hab
      · exact ih_ne e h
    · simp only [pairList, List.pairwise_cons]
      refine ⟨fun e he ↦ ?_, ih_pw⟩
      rcases pairList_mem he with ⟨h1, h2⟩
      exact ⟨fun h ↦ ha_rest (h ▸ h1), fun h ↦ ha_rest (h ▸ h2),
        fun h ↦ hb_not (h ▸ h1), fun h ↦ hb_not (h ▸ h2)⟩

private theorem pairList_map_snd_nodup {α : Type*} {l : List α} (hn : l.Nodup) :
    ((pairList l).map Prod.snd).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact (pairList_ne_and_disjoint hn).2.imp fun h ↦ h.2.2.2

private def rank2Mat {p : ℕ} (w₁ w₂ : Fin p → ZMod 2 × ZMod 2) :
    Matrix (Fin p) (Fin p) (ZMod 2) :=
  Matrix.of fun i j ↦ (w₁ i).1 * (w₂ j).1 + (w₁ i).2 * (w₂ j).2

private def ValidW₁ {p : ℕ} (w₁ : Fin p → ZMod 2 × ZMod 2) : Prop :=
  ∀ i : Fin p, w₁ i = (0, 0) ∨ w₁ i = (1, 0) ∨ w₁ i = (1, 1)

private def ValidW₂ {p : ℕ} (w₂ : Fin p → ZMod 2 × ZMod 2) : Prop :=
  ∀ j : Fin p, w₂ j = (0, 0) ∨ w₂ j = (0, 1) ∨ w₂ j = (1, 1)

private theorem pairwise_symm_forall {α : Type*} {R : α → α → Prop} {l : List α}
    (hsym : ∀ {x y}, R x y → R y x) (hpw : l.Pairwise R) :
    ∀ {x y}, x ∈ l → y ∈ l → x ≠ y → R x y := by
  induction l with
  | nil => intro x y hx; cases hx
  | cons a tl ih =>
    rw [List.pairwise_cons] at hpw
    intro x y hx hy hne
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · exact (hne rfl).elim
    · exact hpw.1 y hy'
    · exact hsym (hpw.1 x hx')
    · exact ih hpw.2 hx' hy' hne

private theorem map_val_attach {α : Type*} (l : List α) : (l.attach.map fun x ↦ x.1) = l := by
  induction l with
  | nil => rfl
  | cons _ _ _ => simp [List.attach_cons]

private theorem exists_halving_step {p m : ℕ}
    (w₁ w₂ : Fin p → ZMod 2 × ZMod 2)
    (hw₁ : ValidW₁ w₁) (hw₂ : ValidW₂ w₂)
    (hS0 : (Finset.univ.filter fun i ↦ w₁ i = (1, 0)).card ≤ m)
    (hS1 : (Finset.univ.filter fun i ↦ w₁ i = (1, 1)).card ≤ m)
    (hT0 : (Finset.univ.filter fun j ↦ w₂ j = (0, 1)).card ≤ m)
    (hT1 : (Finset.univ.filter fun j ↦ w₂ j = (1, 1)).card ≤ m) :
    ∃ (L : CNOTLayer (⊤ : SimpleGraph (Fin p ⊕ Fin p)))
      (U V : Matrix (Fin p) (Fin p) (ZMod 2))
      (w₁' w₂' : Fin p → ZMod 2 × ZMod 2),
      L.toMatrix = Matrix.fromBlocks U 0 0 V ∧
      U * U = 1 ∧
      V * rank2Mat w₁ w₂ = rank2Mat w₁' w₂' * U ∧
      ValidW₁ w₁' ∧ ValidW₂ w₂' ∧
      (Finset.univ.filter fun i ↦ w₁' i = (1, 0)).card ≤ (m + 1) / 2 ∧
      (Finset.univ.filter fun i ↦ w₁' i = (1, 1)).card ≤ (m + 1) / 2 ∧
      (Finset.univ.filter fun j ↦ w₂' j = (0, 1)).card ≤ (m + 1) / 2 ∧
      (Finset.univ.filter fun j ↦ w₂' j = (1, 1)).card ≤ (m + 1) / 2 := by
  classical
  let S₀ := Finset.univ.filter fun i : Fin p ↦ w₁ i = (1, 0)
  let S₁ := Finset.univ.filter fun i : Fin p ↦ w₁ i = (1, 1)
  let T₀ := Finset.univ.filter fun j : Fin p ↦ w₂ j = (0, 1)
  let T₁ := Finset.univ.filter fun j : Fin p ↦ w₂ j = (1, 1)
  let Pr := pairList S₀.toList ++ pairList S₁.toList
  let Pl := pairList T₀.toList ++ pairList T₁.toList
  have hS01 : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro i h0 h1
    have hbad : ((1, 0) : ZMod 2 × ZMod 2) = (1, 1) :=
      (Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2
    exact zero_ne_one (congrArg Prod.snd hbad)
  have hT01 : Disjoint T₀ T₁ := by
    rw [Finset.disjoint_left]
    intro j h0 h1
    have hbad : ((0, 1) : ZMod 2 × ZMod 2) = (1, 1) :=
      (Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2
    exact zero_ne_one (congrArg Prod.fst hbad)
  have hPr_props :
      (∀ e ∈ Pr, e.1 ≠ e.2 ∧ w₁ e.1 = w₁ e.2) ∧
      Pr.Pairwise (fun e₁ e₂ ↦ e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) := by
    obtain ⟨hn0, hp0⟩ := pairList_ne_and_disjoint (Finset.nodup_toList S₀)
    obtain ⟨hn1, hp1⟩ := pairList_ne_and_disjoint (Finset.nodup_toList S₁)
    constructor
    · intro e he
      rcases List.mem_append.mp he with h | h
      · rcases pairList_mem h with ⟨ha, hb⟩
        rw [Finset.mem_toList] at ha hb
        exact ⟨hn0 e h, (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm⟩
      · rcases pairList_mem h with ⟨ha, hb⟩
        rw [Finset.mem_toList] at ha hb
        exact ⟨hn1 e h, (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm⟩
    · rw [List.pairwise_append]
      refine ⟨hp0, hp1, fun e₁ h1 e₂ h2 ↦ ?_⟩
      rcases pairList_mem h1 with ⟨a1, b1⟩
      rcases pairList_mem h2 with ⟨a2, b2⟩
      rw [Finset.mem_toList] at a1 b1 a2 b2
      exact ⟨fun h ↦ Finset.disjoint_left.mp hS01 a1 (h ▸ a2),
        fun h ↦ Finset.disjoint_left.mp hS01 a1 (h ▸ b2),
        fun h ↦ Finset.disjoint_left.mp hS01 b1 (h ▸ a2),
        fun h ↦ Finset.disjoint_left.mp hS01 b1 (h ▸ b2)⟩
  have hPl_props :
      (∀ e ∈ Pl, e.1 ≠ e.2 ∧ w₂ e.1 = w₂ e.2) ∧
      Pl.Pairwise (fun e₁ e₂ ↦ e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) := by
    obtain ⟨hn0, hp0⟩ := pairList_ne_and_disjoint (Finset.nodup_toList T₀)
    obtain ⟨hn1, hp1⟩ := pairList_ne_and_disjoint (Finset.nodup_toList T₁)
    constructor
    · intro e he
      rcases List.mem_append.mp he with h | h
      · rcases pairList_mem h with ⟨ha, hb⟩
        rw [Finset.mem_toList] at ha hb
        exact ⟨hn0 e h, (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm⟩
      · rcases pairList_mem h with ⟨ha, hb⟩
        rw [Finset.mem_toList] at ha hb
        exact ⟨hn1 e h, (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm⟩
    · rw [List.pairwise_append]
      refine ⟨hp0, hp1, fun e₁ h1 e₂ h2 ↦ ?_⟩
      rcases pairList_mem h1 with ⟨a1, b1⟩
      rcases pairList_mem h2 with ⟨a2, b2⟩
      rw [Finset.mem_toList] at a1 b1 a2 b2
      exact ⟨fun h ↦ Finset.disjoint_left.mp hT01 a1 (h ▸ a2),
        fun h ↦ Finset.disjoint_left.mp hT01 a1 (h ▸ b2),
        fun h ↦ Finset.disjoint_left.mp hT01 b1 (h ▸ a2),
        fun h ↦ Finset.disjoint_left.mp hT01 b1 (h ▸ b2)⟩
  let gatesR : List (CNOTGate (⊤ : SimpleGraph (Fin p ⊕ Fin p))) :=
    Pr.attach.map fun x ↦
      { ctrl := Sum.inr x.1.1
        tgt := Sum.inr x.1.2
        adj := fun h ↦ (hPr_props.1 x.1 x.2).1 (Sum.inr_injective h) }
  let gatesL : List (CNOTGate (⊤ : SimpleGraph (Fin p ⊕ Fin p))) :=
    Pl.attach.map fun x ↦
      { ctrl := Sum.inl x.1.2
        tgt := Sum.inl x.1.1
        adj := fun h ↦ (hPl_props.1 x.1 x.2).1 (Sum.inl_injective h).symm }
  have hdisj : (gatesR ++ gatesL).Pairwise CNOTGate.Disjoint := by
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      have hpw : Pr.attach.Pairwise
          (fun x y ↦ x.1.1 ≠ y.1.1 ∧ x.1.1 ≠ y.1.2 ∧ x.1.2 ≠ y.1.1 ∧ x.1.2 ≠ y.1.2) := by
        have h1 : (Pr.attach.map fun x ↦ x.1).Pairwise
            (fun e₁ e₂ ↦ e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) := by
          rw [map_val_attach]; exact hPr_props.2
        exact List.pairwise_map.mp h1
      refine hpw.imp fun h ↦ (CNOTGate.disjoint_iff_support ..).mpr ?_
      rw [CNOTGate.support_eq, CNOTGate.support_eq, Set.disjoint_left]
      intro v hv1 hv2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h' | h'
      · exact h.1 (Sum.inr_injective h')
      · exact h.2.1 (Sum.inr_injective h')
      · exact h.2.2.1 (Sum.inr_injective h')
      · exact h.2.2.2 (Sum.inr_injective h')
    · rw [List.pairwise_map]
      have hpw : Pl.attach.Pairwise
          (fun x y ↦ x.1.1 ≠ y.1.1 ∧ x.1.1 ≠ y.1.2 ∧ x.1.2 ≠ y.1.1 ∧ x.1.2 ≠ y.1.2) := by
        have h1 : (Pl.attach.map fun x ↦ x.1).Pairwise
            (fun e₁ e₂ ↦ e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) := by
          rw [map_val_attach]; exact hPl_props.2
        exact List.pairwise_map.mp h1
      refine hpw.imp fun h ↦ (CNOTGate.disjoint_iff_support ..).mpr ?_
      rw [CNOTGate.support_eq, CNOTGate.support_eq, Set.disjoint_left]
      intro v hv1 hv2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h' | h'
      · exact h.2.2.2 (Sum.inl_injective h')
      · exact h.2.2.1 (Sum.inl_injective h')
      · exact h.2.1 (Sum.inl_injective h')
      · exact h.1 (Sum.inl_injective h')
    · intro g₁ hg1 g₂ hg2
      simp only [gatesR, gatesL, List.mem_map] at hg1 hg2
      rcases hg1 with ⟨x, _, rfl⟩
      rcases hg2 with ⟨y, _, rfl⟩
      refine (CNOTGate.disjoint_iff_support ..).mpr ?_
      rw [CNOTGate.support_eq, CNOTGate.support_eq, Set.disjoint_left]
      intro v hv1 hv2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;> cases h
  let L : CNOTLayer (⊤ : SimpleGraph (Fin p ⊕ Fin p)) := ⟨gatesR ++ gatesL, hdisj⟩
  let U : Matrix (Fin p) (Fin p) (ZMod 2) := Matrix.of fun a b ↦ L.toMatrix (Sum.inl a) (Sum.inl b)
  let V : Matrix (Fin p) (Fin p) (ZMod 2) := Matrix.of fun a b ↦ L.toMatrix (Sum.inr a) (Sum.inr b)
  let I : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) (ZMod 2) := 1
  have hL_blk : L.toMatrix = Matrix.fromBlocks U 0 0 V := by
    have htr : ∀ a b : Fin p, L.toMatrix (Sum.inl a) (Sum.inr b) = 0 := by
      intro a b
      have hmul : (L.toMatrix * I) (Sum.inl a) (Sum.inr b) = 0 := by
        by_cases hex : ∃ g ∈ L.gates, g.tgt = Sum.inl a
        · rcases hex with ⟨g, hg, hgtgt⟩
          have hgL : g ∈ gatesL := by
            rcases List.mem_append.mp hg with hgR | hgL
            · simp only [gatesR, List.mem_map] at hgR
              rcases hgR with ⟨x, _, rfl⟩; cases hgtgt
            · exact hgL
          simp only [gatesL, List.mem_map] at hgL
          rcases hgL with ⟨x, _, rfl⟩
          have hact := CNOTLayer.toMatrix_mul_apply_of_mem L I hg (Sum.inr b)
          rw [hgtgt] at hact
          simpa [I, Matrix.one_apply] using hact
        · have hact := CNOTLayer.toMatrix_mul_apply_of_not_tgt L I (Sum.inl a) (Sum.inr b)
            (fun g hg heq ↦ hex ⟨g, hg, heq.symm⟩)
          simpa [I, Matrix.one_apply] using hact
      simpa [I, mul_one] using hmul
    have hbl : ∀ a b : Fin p, L.toMatrix (Sum.inr a) (Sum.inl b) = 0 := by
      intro a b
      have hmul : (L.toMatrix * I) (Sum.inr a) (Sum.inl b) = 0 := by
        by_cases hex : ∃ g ∈ L.gates, g.tgt = Sum.inr a
        · rcases hex with ⟨g, hg, hgtgt⟩
          have hgR : g ∈ gatesR := by
            rcases List.mem_append.mp hg with hgR | hgL
            · exact hgR
            · simp only [gatesL, List.mem_map] at hgL
              rcases hgL with ⟨x, _, rfl⟩; cases hgtgt
          simp only [gatesR, List.mem_map] at hgR
          rcases hgR with ⟨x, _, rfl⟩
          have hact := CNOTLayer.toMatrix_mul_apply_of_mem L I hg (Sum.inl b)
          rw [hgtgt] at hact
          simpa [I, Matrix.one_apply] using hact
        · have hact := CNOTLayer.toMatrix_mul_apply_of_not_tgt L I (Sum.inr a) (Sum.inl b)
            (fun g hg heq ↦ hex ⟨g, hg, heq.symm⟩)
          simpa [I, Matrix.one_apply] using hact
      simpa [I, mul_one] using hmul
    ext (a | a) (b | b)
    · rfl
    · exact htr a b
    · exact hbl a b
    · rfl
  have hU_sq : U * U = 1 := by
    have hL2 : L.toMatrix * L.toMatrix = 1 := CNOTLayer.toMatrix_mul_self L
    rw [hL_blk, Matrix.fromBlocks_multiply] at hL2
    ext a b
    have h := congrFun (congrFun hL2 (Sum.inl a)) (Sum.inl b)
    simpa [Matrix.one_apply] using h
  let killR : Finset (Fin p) := (Pr.map Prod.snd).toFinset
  let killL : Finset (Fin p) := (Pl.map Prod.snd).toFinset
  let w₁' : Fin p → ZMod 2 × ZMod 2 := fun i ↦ if i ∈ killR then (0, 0) else w₁ i
  let w₂' : Fin p → ZMod 2 × ZMod 2 := fun j ↦ if j ∈ killL then (0, 0) else w₂ j
  have hVw₁ : ∀ (i : Fin p) (c : Fin 2),
      (∑ r : Fin p, V i r * (if c = 0 then (w₁ r).1 else (w₁ r).2)) =
        (if c = 0 then (w₁' i).1 else (w₁' i).2) := by
    intro i c
    let v : Fin p ⊕ Fin p → ZMod 2 :=
      Sum.elim (fun _ ↦ 0) (fun r ↦ if c = 0 then (w₁ r).1 else (w₁ r).2)
    let Mv : Matrix (Fin p ⊕ Fin p) (Fin 1) (ZMod 2) := Matrix.of fun x _ ↦ v x
    have hLHS : (∑ r : Fin p, V i r * (if c = 0 then (w₁ r).1 else (w₁ r).2)) =
        (L.toMatrix * Mv) (Sum.inr i) 0 := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type, hL_blk]
      simp [Mv, v]
    rw [hLHS]
    by_cases hi : i ∈ killR
    · simp only [w₁', hi, ↓reduceIte, ite_self]
      simp only [killR, List.mem_toFinset, List.mem_map] at hi
      rcases hi with ⟨e, he, rfl⟩
      have hg_mem : (⟨Sum.inr e.1, Sum.inr e.2,
          fun h ↦ (hPr_props.1 e he).1 (Sum.inr_injective h)⟩ :
          CNOTGate (⊤ : SimpleGraph (Fin p ⊕ Fin p))) ∈ L.gates :=
        List.mem_append_left _ (List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩)
      have hact := CNOTLayer.toMatrix_mul_apply_of_mem L Mv hg_mem 0
      dsimp only [Mv, Matrix.of_apply, v, Sum.elim_inr] at hact
      rw [hact, (hPr_props.1 e he).2, zmod2_add_self]
    · simp only [w₁', hi, ↓reduceIte]
      have hact := CNOTLayer.toMatrix_mul_apply_of_not_tgt L Mv (Sum.inr i) 0 fun g hg heq ↦ by
        rcases List.mem_append.mp hg with hgR | hgL
        · simp only [gatesR, List.mem_map] at hgR
          rcases hgR with ⟨x, _, rfl⟩
          exact hi (List.mem_toFinset.mpr
            (List.mem_map.mpr ⟨x.1, x.2, (Sum.inr_injective heq).symm⟩))
        · simp only [gatesL, List.mem_map] at hgL
          rcases hgL with ⟨x, _, rfl⟩
          cases heq
      simpa [Mv, v] using hact
  have hPl_sym : ∀ {e₁ e₂}, e₁ ∈ Pl → e₂ ∈ Pl → e₁ ≠ e₂ →
      e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 :=
    pairwise_symm_forall (fun h ↦ ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩) hPl_props.2
  have hUw₂ : ∀ (j : Fin p) (c : Fin 2),
      (∑ s : Fin p, U s j * (if c = 0 then (w₂ s).1 else (w₂ s).2)) =
        (if c = 0 then (w₂' j).1 else (w₂' j).2) := by
    intro j c
    have hU_entry : ∀ s : Fin p,
        U s j = (if s = j then 1 else 0) + (if (s, j) ∈ Pl then 1 else 0) := by
      intro s
      have hmul : U s j = (L.toMatrix * I) (Sum.inl s) (Sum.inl j) := by
        simp [U, I]
      rw [hmul]
      by_cases hs : ∃ b : Fin p, (s, b) ∈ Pl
      · rcases hs with ⟨b, hsb⟩
        have hg_mem : (⟨Sum.inl b, Sum.inl s,
            fun h ↦ (hPl_props.1 (s, b) hsb).1 (Sum.inl_injective h).symm⟩ :
            CNOTGate (⊤ : SimpleGraph (Fin p ⊕ Fin p))) ∈ L.gates :=
          List.mem_append_right _ (List.mem_map.mpr ⟨⟨(s, b), hsb⟩, List.mem_attach _ _, rfl⟩)
        have hact := CNOTLayer.toMatrix_mul_apply_of_mem L I hg_mem (Sum.inl j)
        dsimp only at hact
        rw [hact]
        have hiff : (s, j) ∈ Pl ↔ b = j := by
          constructor
          · intro hsj
            by_contra hbj
            have hne_pair : (s, b) ≠ (s, j) := fun h ↦ hbj (congrArg Prod.snd h)
            exact (hPl_sym hsb hsj hne_pair).1 rfl
          · rintro rfl; exact hsb
        simp [hiff, I, Matrix.one_apply]
      · have hnot_mem : (s, j) ∉ Pl := fun h ↦ hs ⟨j, h⟩
        simp only [hnot_mem, ↓reduceIte, add_zero]
        have hact := CNOTLayer.toMatrix_mul_apply_of_not_tgt L I (Sum.inl s) (Sum.inl j)
          fun g hg heq ↦ by
            rcases List.mem_append.mp hg with hgR | hgL
            · simp only [gatesR, List.mem_map] at hgR
              rcases hgR with ⟨x, _, rfl⟩; cases heq
            · simp only [gatesL, List.mem_map] at hgL
              rcases hgL with ⟨x, _, rfl⟩
              exact hs ⟨x.1.2, (Sum.inl_injective heq) ▸ x.2⟩
        simpa [I, Matrix.one_apply] using hact
    simp_rw [hU_entry, add_mul]
    rw [Finset.sum_add_distrib]
    have hdiag : (∑ s : Fin p, (if s = j then (1 : ZMod 2) else 0) *
        (if c = 0 then (w₂ s).1 else (w₂ s).2)) = (if c = 0 then (w₂ j).1 else (w₂ j).2) := by
      simp
    rw [hdiag]
    by_cases hj : j ∈ killL
    · simp only [w₂', hj, ↓reduceIte, ite_self]
      simp only [killL, List.mem_toFinset, List.mem_map] at hj
      rcases hj with ⟨e, he, rfl⟩
      have huniq : ∀ s : Fin p, (s, e.2) ∈ Pl ↔ s = e.1 := by
        intro s
        constructor
        · intro hse
          by_contra hsne
          exact (hPl_sym hse he (fun h ↦ hsne (congrArg Prod.fst h))).2.2.2 rfl
        · rintro rfl; exact he
      have hoff : (∑ s : Fin p, (if (s, e.2) ∈ Pl then (1 : ZMod 2) else 0) *
          (if c = 0 then (w₂ s).1 else (w₂ s).2)) = (if c = 0 then (w₂ e.1).1 else (w₂ e.1).2) := by
        simp_rw [huniq]; simp
      rw [hoff, (hPl_props.1 e he).2, zmod2_add_self]
    · simp only [w₂', hj, ↓reduceIte]
      have hoff : (∑ s : Fin p, (if (s, j) ∈ Pl then (1 : ZMod 2) else 0) *
          (if c = 0 then (w₂ s).1 else (w₂ s).2)) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hnot : (s, j) ∉ Pl := fun h ↦
          hj (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(s, j), h, rfl⟩))
        simp [hnot]
      rw [hoff, add_zero]
  have hmat_eq : V * rank2Mat w₁ w₂ = rank2Mat w₁' w₂' * U := by
    have hmulU : (V * rank2Mat w₁ w₂) * U = rank2Mat w₁' w₂' := by
      ext i j
      simp only [Matrix.mul_apply, rank2Mat, Matrix.of_apply]
      calc ∑ s : Fin p, (∑ r : Fin p, V i r * ((w₁ r).1 * (w₂ s).1 + (w₁ r).2 * (w₂ s).2)) *
            U s j
          = ∑ s : Fin p, (∑ r : Fin p, V i r * (w₁ r).1 * (w₂ s).1 * U s j +
              ∑ r : Fin p, V i r * (w₁ r).2 * (w₂ s).2 * U s j) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ = (∑ r : Fin p, V i r * (w₁ r).1) * (∑ s : Fin p, U s j * (w₂ s).1) +
            (∑ r : Fin p, V i r * (w₁ r).2) * (∑ s : Fin p, U s j * (w₂ s).2) := by
            rw [Finset.sum_add_distrib, Finset.sum_mul_sum, Finset.sum_mul_sum]
            congr 1
            · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦
                Finset.sum_congr rfl fun r _ ↦ by ring
            · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦
                Finset.sum_congr rfl fun r _ ↦ by ring
        _ = (w₁' i).1 * (w₂' j).1 + (w₁' i).2 * (w₂' j).2 := by
            have h10 := hVw₁ i 0; have h11 := hVw₁ i 1
            have h20 := hUw₂ j 0; have h21 := hUw₂ j 1
            simp only [↓reduceIte, one_ne_zero] at h10 h11 h20 h21
            rw [h10, h11, h20, h21]
    calc V * rank2Mat w₁ w₂ = ((V * rank2Mat w₁ w₂) * U) * U := by
          rw [Matrix.mul_assoc, hU_sq, mul_one]
      _ = rank2Mat w₁' w₂' * U := by rw [hmulU]
  have hcard_halve : ∀ (S : Finset (Fin p)) (K : Finset (Fin p)) (v : ZMod 2 × ZMod 2)
      (w : Fin p → ZMod 2 × ZMod 2),
      v ≠ (0, 0) →
      S = Finset.univ.filter (fun i ↦ w i = v) →
      ((pairList S.toList).map Prod.snd).toFinset ⊆ K →
      S.card ≤ m →
      (Finset.univ.filter fun i ↦ (if i ∈ K then (0, 0) else w i) = v).card ≤ (m + 1) / 2 := by
    intro S K v w hv0 hS hsub hSm
    let K₀ : Finset (Fin p) := ((pairList S.toList).map Prod.snd).toFinset
    have hK₀_sub : K₀ ⊆ S := by
      intro x hx
      rw [List.mem_toFinset, List.mem_map] at hx
      rcases hx with ⟨e, he, rfl⟩
      exact Finset.mem_toList.mp (pairList_mem he).2
    have hK₀_card : K₀.card = S.card / 2 := by
      rw [List.toFinset_card_of_nodup (pairList_map_snd_nodup (Finset.nodup_toList S)),
        List.length_map, pairList_length, Finset.length_toList]
    have hflt_sub : (Finset.univ.filter fun i ↦ (if i ∈ K then (0, 0) else w i) = v) ⊆ S \ K₀ := by
      intro i hi
      rw [Finset.mem_filter] at hi
      by_cases hiK : i ∈ K
      · simp only [hiK, ↓reduceIte] at hi; exact False.elim (hv0 hi.2.symm)
      · simp only [hiK, ↓reduceIte] at hi
        refine Finset.mem_sdiff.mpr ⟨?_, fun h0 ↦ hiK (hsub h0)⟩
        rw [hS]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩
    have hle := Finset.card_le_card hflt_sub
    rw [Finset.card_sdiff_of_subset hK₀_sub, hK₀_card] at hle
    omega
  refine ⟨L, U, V, w₁', w₂', hL_blk, hU_sq, hmat_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ killR
    · left; simp [w₁', hi]
    · simpa [w₁', hi] using hw₁ i
  · intro j
    by_cases hj : j ∈ killL
    · left; simp [w₂', hj]
    · simpa [w₂', hj] using hw₂ j
  · exact hcard_halve S₀ killR (1, 0) w₁ (by decide) rfl
      (fun x hx ↦ by
        rw [List.mem_toFinset, List.mem_map] at hx ⊢
        rcases hx with ⟨e, he, rfl⟩
        exact ⟨e, List.mem_append_left _ he, rfl⟩) hS0
  · exact hcard_halve S₁ killR (1, 1) w₁ (by decide) rfl
      (fun x hx ↦ by
        rw [List.mem_toFinset, List.mem_map] at hx ⊢
        rcases hx with ⟨e, he, rfl⟩
        exact ⟨e, List.mem_append_right _ he, rfl⟩) hS1
  · exact hcard_halve T₀ killL (0, 1) w₂ (by decide) rfl
      (fun x hx ↦ by
        rw [List.mem_toFinset, List.mem_map] at hx ⊢
        rcases hx with ⟨e, he, rfl⟩
        exact ⟨e, List.mem_append_left _ he, rfl⟩) hT0
  · exact hcard_halve T₁ killL (1, 1) w₂ (by decide) rfl
      (fun x hx ↦ by
        rw [List.mem_toFinset, List.mem_map] at hx ⊢
        rcases hx with ⟨e, he, rfl⟩
        exact ⟨e, List.mem_append_right _ he, rfl⟩) hT1

private theorem exists_halving_iter {p : ℕ} :
    ∀ (k : ℕ) (w₁ w₂ : Fin p → ZMod 2 × ZMod 2),
      ValidW₁ w₁ → ValidW₂ w₂ →
      (Finset.univ.filter fun i ↦ w₁ i = (1, 0)).card ≤ 2 ^ k →
      (Finset.univ.filter fun i ↦ w₁ i = (1, 1)).card ≤ 2 ^ k →
      (Finset.univ.filter fun j ↦ w₂ j = (0, 1)).card ≤ 2 ^ k →
      (Finset.univ.filter fun j ↦ w₂ j = (1, 1)).card ≤ 2 ^ k →
      ∃ (C : CNOTCircuit (⊤ : SimpleGraph (Fin p ⊕ Fin p)))
        (U V : Matrix (Fin p) (Fin p) (ZMod 2))
        (w₁' w₂' : Fin p → ZMod 2 × ZMod 2),
        C.depth ≤ k ∧
        C.toMatrix = Matrix.fromBlocks U 0 0 V ∧
        V * rank2Mat w₁ w₂ = rank2Mat w₁' w₂' * U ∧
        ValidW₁ w₁' ∧ ValidW₂ w₂' ∧
        (Finset.univ.filter fun i ↦ w₁' i = (1, 0)).card ≤ 1 ∧
        (Finset.univ.filter fun i ↦ w₁' i = (1, 1)).card ≤ 1 ∧
        (Finset.univ.filter fun j ↦ w₂' j = (0, 1)).card ≤ 1 ∧
        (Finset.univ.filter fun j ↦ w₂' j = (1, 1)).card ≤ 1
  | 0, w₁, w₂, hw₁, hw₂, hS0, hS1, hT0, hT1 =>
    ⟨CNOTCircuit.empty, 1, 1, w₁, w₂, by simp [CNOTCircuit.depth_empty],
      by
        rw [CNOTCircuit.toMatrix_empty]
        ext (a | a) (b | b) <;> simp [Matrix.one_apply],
      by simp, hw₁, hw₂, hS0, hS1, hT0, hT1⟩
  | k + 1, w₁, w₂, hw₁, hw₂, hS0, hS1, hT0, hT1 => by
    obtain ⟨L, U₁, V₁, w₁m, w₂m, hL_blk, _, hV1, hw₁m, hw₂m, hS0m, hS1m, hT0m, hT1m⟩ :=
      exists_halving_step w₁ w₂ hw₁ hw₂ hS0 hS1 hT0 hT1
    have hpow : (2 ^ (k + 1) + 1) / 2 ≤ 2 ^ k := by rw [pow_succ]; omega
    obtain ⟨C₂, U₂, V₂, w₁', w₂', hd₂, hC₂_blk, hV2, hw₁', hw₂', hS0', hS1', hT0', hT1'⟩ :=
      exists_halving_iter k w₁m w₂m hw₁m hw₂m
        (hS0m.trans hpow) (hS1m.trans hpow) (hT0m.trans hpow) (hT1m.trans hpow)
    refine ⟨(CNOTCircuit.singleLayer L).append C₂, U₂ * U₁, V₂ * V₁, w₁', w₂', ?_, ?_, ?_,
      hw₁', hw₂', hS0', hS1', hT0', hT1'⟩
    · rw [CNOTCircuit.depth_append, CNOTCircuit.depth_singleLayer]; omega
    · rw [CNOTCircuit.toMatrix_append, CNOTCircuit.toMatrix_singleLayer, hC₂_blk, hL_blk,
        Matrix.fromBlocks_multiply]
      simp
    · calc (V₂ * V₁) * rank2Mat w₁ w₂ = V₂ * (V₁ * rank2Mat w₁ w₂) := Matrix.mul_assoc ..
        _ = V₂ * (rank2Mat w₁m w₂m * U₁) := by rw [hV1]
        _ = (V₂ * rank2Mat w₁m w₂m) * U₁ := (Matrix.mul_assoc ..).symm
        _ = (rank2Mat w₁' w₂' * U₂) * U₁ := by rw [hV2]
        _ = rank2Mat w₁' w₂' * (U₂ * U₁) := Matrix.mul_assoc ..

/-- **Shared Maslov–Yang zeroing engine (`main.tex:1111-1116`)**: for any `p × p` binary matrix `B`,
there exists a block-lower-triangular CNOT circuit `C` on `⊤` of depth at most
`2 + p / 2 + Nat.clog 2 p` that zeroes the bottom-left block of `Matrix.fromBlocks 1 0 B 1`. -/
private theorem exists_improved_zeroing_circuit {p : ℕ}
    (B : Matrix (Fin p) (Fin p) (ZMod 2)) :
    ∃ C : CNOTCircuit (⊤ : SimpleGraph (Fin p ⊕ Fin p)),
      C.depth ≤ 2 + p / 2 + Nat.clog 2 p ∧
      (∀ a b : Fin p, C.toMatrix (Sum.inl a) (Sum.inr b) = 0) ∧
      (∀ a b : Fin p,
        (C.toMatrix * Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) (ZMod 2)) 0 B
          (1 : Matrix (Fin p) (Fin p) (ZMod 2)))
          (Sum.inr a) (Sum.inl b) = 0) := by
  classical
  obtain ⟨B', v₁, v₂, hdecomp, hrowB', hcolB'⟩ := exists_balanced_rank2_decomp B
  obtain ⟨C₁, hd₁, hC₁⟩ := exists_bipartite_lower_circuit B' hrowB' hcolB'
  let w₁ : Fin p → ZMod 2 × ZMod 2 := fun i ↦ (1, v₂ i)
  let w₂ : Fin p → ZMod 2 × ZMod 2 := fun j ↦ (v₁ j, 1)
  have hR_eq : B' + B = rank2Mat w₁ w₂ := by
    ext i j
    simp only [Matrix.add_apply, rank2Mat, Matrix.of_apply, w₁, w₂, one_mul, mul_one]
    rw [add_comm, hdecomp i j]
  have hw₁ : ValidW₁ w₁ := fun i ↦ by
    rcases zmod2_eq_zero_or_one (v₂ i) with h | h <;> simp [w₁, h]
  have hw₂ : ValidW₂ w₂ := fun j ↦ by
    rcases zmod2_eq_zero_or_one (v₁ j) with h | h <;> simp [w₂, h]
  have hp_le : p ≤ 2 ^ Nat.clog 2 p := Nat.le_pow_clog (by decide) p
  have hcard_le : ∀ S : Finset (Fin p), S.card ≤ 2 ^ Nat.clog 2 p := fun S ↦
    (Finset.card_le_univ S).trans (by rw [Fintype.card_fin]; exact hp_le)
  obtain ⟨C₂, U, V, w₁', w₂', hd₂, hC₂, hV, hw₁', hw₂', hS0', hS1', hT0', hT1'⟩ :=
    exists_halving_iter (Nat.clog 2 p) w₁ w₂ hw₁ hw₂
      (hcard_le _) (hcard_le _) (hcard_le _) (hcard_le _)
  let R' := rank2Mat w₁' w₂'
  have hrowR' : ∀ i : Fin p, (Finset.univ.filter fun j : Fin p ↦ R' i j = 1).card ≤ 2 := by
    intro i
    have hsub : (Finset.univ.filter fun j : Fin p ↦ R' i j = 1) ⊆
        (Finset.univ.filter fun j : Fin p ↦ w₂' j = (0, 1)) ∪
        (Finset.univ.filter fun j : Fin p ↦ w₂' j = (1, 1)) := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rcases hw₂' j with h0 | h1 | h2
      · exfalso
        have : R' i j = 0 := by simp [R', rank2Mat, h0]
        rw [this] at hj; exact zero_ne_one hj.2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (by omega)
  have hcolR' : ∀ j : Fin p, (Finset.univ.filter fun i : Fin p ↦ R' i j = 1).card ≤ 2 := by
    intro j
    have hsub : (Finset.univ.filter fun i : Fin p ↦ R' i j = 1) ⊆
        (Finset.univ.filter fun i : Fin p ↦ w₁' i = (1, 0)) ∪
        (Finset.univ.filter fun i : Fin p ↦ w₁' i = (1, 1)) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rcases hw₁' i with h0 | h1 | h2
      · exfalso
        have : R' i j = 0 := by simp [R', rank2Mat, h0]
        rw [this] at hi; exact zero_ne_one hi.2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (by omega)
  obtain ⟨C₃, hd₃, hC₃⟩ := exists_bipartite_lower_circuit R' hrowR' hcolR'
  refine ⟨(C₁.append C₂).append C₃, ?_, ?_, ?_⟩
  · rw [CNOTCircuit.depth_append, CNOTCircuit.depth_append]; omega
  · intro a b
    rw [CNOTCircuit.toMatrix_append, CNOTCircuit.toMatrix_append, hC₃, hC₂, hC₁,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp
  · intro a b
    have hprod : ((C₁.append C₂).append C₃).toMatrix *
          Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) (ZMod 2)) 0 B 1 =
        Matrix.fromBlocks U 0 0 V := by
      rw [CNOTCircuit.toMatrix_append, CNOTCircuit.toMatrix_append, hC₃, hC₂, hC₁]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, fromBlocks_lower_mul B' B, hR_eq]
      rw [Matrix.fromBlocks_multiply]
      simp only [mul_one, mul_zero, zero_mul, add_zero, zero_add]
      rw [Matrix.fromBlocks_multiply]
      simp only [one_mul, zero_mul, add_zero, mul_zero, zero_add, hV]
      have h0 : R' * U + R' * U = 0 := by ext x y; simp [zmod2_add_self]
      rw [h0]
    rw [hprod]
    simp

/-! ## Generic Lifting from Lower-Zeroing Circuits to Problems 1 and 2 -/

private theorem solvesProblem1_top_of_zeroing {p d : ℕ}
    (hzero : ∀ B : Matrix (Fin p) (Fin p) (ZMod 2),
      ∃ C : CNOTCircuit (⊤ : SimpleGraph (Fin p ⊕ Fin p)),
        C.depth ≤ d ∧
        (∀ a b : Fin p, C.toMatrix (Sum.inl a) (Sum.inr b) = 0) ∧
        (∀ a b : Fin p,
          (C.toMatrix * Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) (ZMod 2)) 0 B
            (1 : Matrix (Fin p) (Fin p) (ZMod 2)))
            (Sum.inr a) (Sum.inl b) = 0)) :
    SolvesProblem1 (⊤ : SimpleGraph (Fin p ⊕ Fin p)) (1 + d) := by
  rw [solvesProblem1_iff]
  intro B hB
  obtain ⟨L, hA1⟩ := exists_depth_one_top_unit B hB
  let B' : Matrix (Fin p ⊕ Fin p) (Fin p) (ZMod 2) := L.toMatrix * B
  let A₁ : Matrix (Fin p) (Fin p) (ZMod 2) := Matrix.of fun a j ↦ B' (Sum.inl a) j
  let A₂ : Matrix (Fin p) (Fin p) (ZMod 2) := Matrix.of fun a j ↦ B' (Sum.inr a) j
  rcases hA1 with ⟨u₁, hu₁⟩
  let A₁inv : Matrix (Fin p) (Fin p) (ZMod 2) := u₁.inv
  have hA₁inv : A₁inv * A₁ = 1 := by
    have hA₁_eq : (u₁ : Matrix (Fin p) (Fin p) (ZMod 2)) = A₁ := hu₁
    rw [← hA₁_eq]; exact u₁.inv_val
  let M : Matrix (Fin p) (Fin p) (ZMod 2) := A₂ * A₁inv
  obtain ⟨C₂, hd₂, _, hC₂z⟩ := hzero M
  refine ⟨(CNOTCircuit.singleLayer L).append C₂, ?_, ?_⟩
  · rw [CNOTCircuit.depth_append, CNOTCircuit.depth_singleLayer]; omega
  · intro a j
    rw [CNOTCircuit.toMatrix_append, CNOTCircuit.toMatrix_singleLayer, Matrix.mul_assoc]
    change (C₂.toMatrix * B') (Sum.inr a) j = 0
    let Ip : Matrix (Fin p) (Fin p) (ZMod 2) := 1
    have hB'_fac : ∀ x : Fin p ⊕ Fin p, ∀ k : Fin p,
        B' x k = ∑ t : Fin p, Matrix.fromBlocks Ip 0 M Ip x (Sum.inl t) * A₁ t k := by
      rintro (x | x) k
      · simp [A₁, Ip, Matrix.one_apply]
      · simp only [Matrix.fromBlocks_apply₂₁, M]
        have hmul : (A₂ * A₁inv) * A₁ = A₂ := by rw [Matrix.mul_assoc, hA₁inv, mul_one]
        exact (congrFun (congrFun hmul x) k).symm
    rw [Matrix.mul_apply]
    simp_rw [hB'_fac]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hsum : ∑ x : Fin p ⊕ Fin p,
        C₂.toMatrix (Sum.inr a) x * (Matrix.fromBlocks Ip 0 M Ip x (Sum.inl t) * A₁ t j) =
        (C₂.toMatrix * Matrix.fromBlocks Ip 0 M Ip) (Sum.inr a) (Sum.inl t) * A₁ t j := by
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum, hC₂z a t, zero_mul]

private theorem solvesProblem2_top_of_zeroing {p d : ℕ}
    (hzero : ∀ B : Matrix (Fin p) (Fin p) (ZMod 2),
      ∃ C : CNOTCircuit (⊤ : SimpleGraph (Fin p ⊕ Fin p)),
        C.depth ≤ d ∧
        (∀ a b : Fin p, C.toMatrix (Sum.inl a) (Sum.inr b) = 0) ∧
        (∀ a b : Fin p,
          (C.toMatrix * Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) (ZMod 2)) 0 B
            (1 : Matrix (Fin p) (Fin p) (ZMod 2)))
            (Sum.inr a) (Sum.inl b) = 0)) :
    SolvesProblem2 (⊤ : SimpleGraph (Fin p ⊕ Fin p)) (2 + d) := by
  rw [solvesProblem2_iff_canonical]
  intro A
  let mkG1 (a : Fin p) : CNOTGate (⊤ : SimpleGraph (Fin p ⊕ Fin p)) :=
    { ctrl := Sum.inl a, tgt := Sum.inr a, adj := Sum.inl_ne_inr }
  let mkG2 (a : Fin p) : CNOTGate (⊤ : SimpleGraph (Fin p ⊕ Fin p)) :=
    { ctrl := Sum.inr a, tgt := Sum.inl a, adj := Sum.inr_ne_inl }
  have hdisj1 : ((List.finRange p).map mkG1).Pairwise CNOTGate.Disjoint := by
    rw [List.pairwise_map]
    refine (List.nodup_finRange p).imp_of_mem fun {a b} _ _ hab ↦
      (CNOTGate.disjoint_iff_support ..).mpr ?_
    rw [CNOTGate.support_eq, CNOTGate.support_eq, Set.disjoint_left]
    intro v hv1 hv2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv1 hv2
    rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
    · exact hab (Sum.inl_injective h)
    · simp [mkG1] at h
    · simp [mkG1] at h
    · exact hab (Sum.inr_injective h)
  have hdisj2 : ((List.finRange p).map mkG2).Pairwise CNOTGate.Disjoint := by
    rw [List.pairwise_map]
    refine (List.nodup_finRange p).imp_of_mem fun {a b} _ _ hab ↦
      (CNOTGate.disjoint_iff_support ..).mpr ?_
    rw [CNOTGate.support_eq, CNOTGate.support_eq, Set.disjoint_left]
    intro v hv1 hv2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv1 hv2
    rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
    · exact hab (Sum.inr_injective h)
    · simp [mkG2] at h
    · simp [mkG2] at h
    · exact hab (Sum.inl_injective h)
  let L₁ : CNOTLayer (⊤ : SimpleGraph (Fin p ⊕ Fin p)) := ⟨(List.finRange p).map mkG1, hdisj1⟩
  let L₂ : CNOTLayer (⊤ : SimpleGraph (Fin p ⊕ Fin p)) := ⟨(List.finRange p).map mkG2, hdisj2⟩
  let I : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) (ZMod 2) := 1
  let Ip : Matrix (Fin p) (Fin p) (ZMod 2) := 1
  have hL₁_mat : L₁.toMatrix = Matrix.fromBlocks Ip 0 Ip Ip := by
    have hmul : L₁.toMatrix * I = Matrix.fromBlocks Ip 0 Ip Ip := by
      ext (a | a) (b | b)
      · have h := CNOTLayer.toMatrix_mul_apply_of_not_tgt L₁ I (Sum.inl a) (Sum.inl b)
          (fun g hg heq ↦ by
            simp only [L₁, List.mem_map] at hg
            rcases hg with ⟨_, _, rfl⟩; simp [mkG1] at heq)
        simpa [I, Ip, Matrix.one_apply] using h
      · have h := CNOTLayer.toMatrix_mul_apply_of_not_tgt L₁ I (Sum.inl a) (Sum.inr b)
          (fun g hg heq ↦ by
            simp only [L₁, List.mem_map] at hg
            rcases hg with ⟨_, _, rfl⟩; simp [mkG1] at heq)
        simpa [I, Ip, Matrix.one_apply] using h
      · have hg : mkG1 a ∈ L₁.gates := List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩
        simpa [mkG1, I, Ip, Matrix.one_apply] using
          CNOTLayer.toMatrix_mul_apply_of_mem L₁ I hg (Sum.inl b)
      · have hg : mkG1 a ∈ L₁.gates := List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩
        simpa [mkG1, I, Ip, Matrix.one_apply] using
          CNOTLayer.toMatrix_mul_apply_of_mem L₁ I hg (Sum.inr b)
    simpa [I, mul_one] using hmul
  have hL₂_mat : L₂.toMatrix = Matrix.fromBlocks Ip Ip 0 Ip := by
    have hmul : L₂.toMatrix * I = Matrix.fromBlocks Ip Ip 0 Ip := by
      ext (a | a) (b | b)
      · have hg : mkG2 a ∈ L₂.gates := List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩
        simpa [mkG2, I, Ip, Matrix.one_apply] using
          CNOTLayer.toMatrix_mul_apply_of_mem L₂ I hg (Sum.inl b)
      · have hg : mkG2 a ∈ L₂.gates := List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩
        simpa [mkG2, I, Ip, Matrix.one_apply] using
          CNOTLayer.toMatrix_mul_apply_of_mem L₂ I hg (Sum.inr b)
      · have h := CNOTLayer.toMatrix_mul_apply_of_not_tgt L₂ I (Sum.inr a) (Sum.inl b)
          (fun g hg heq ↦ by
            simp only [L₂, List.mem_map] at hg
            rcases hg with ⟨_, _, rfl⟩; simp [mkG2] at heq)
        simpa [I, Ip, Matrix.one_apply] using h
      · have h := CNOTLayer.toMatrix_mul_apply_of_not_tgt L₂ I (Sum.inr a) (Sum.inr b)
          (fun g hg heq ↦ by
            simp only [L₂, List.mem_map] at hg
            rcases hg with ⟨_, _, rfl⟩; simp [mkG2] at heq)
        simpa [I, Ip, Matrix.one_apply] using h
    simpa [I, mul_one] using hmul
  have hstep2 : (L₂.toMatrix * L₁.toMatrix) * Matrix.fromBlocks A 1 1 0 =
      Matrix.fromBlocks Ip 0 (A + 1) Ip := by
    have h11 : Ip + Ip = 0 := by ext x y; simp [Ip, zmod2_add_self]
    have h21 : L₂.toMatrix * L₁.toMatrix = Matrix.fromBlocks 0 Ip Ip Ip := by
      rw [hL₂_mat, hL₁_mat, Matrix.fromBlocks_multiply]
      simp [Ip, h11]
    rw [h21, Matrix.fromBlocks_multiply]
    simp [Ip]
  obtain ⟨Cz, hdz, hCz_tr, hCz_bl⟩ := hzero (A + 1)
  let C12 : CNOTCircuit (⊤ : SimpleGraph (Fin p ⊕ Fin p)) :=
    (CNOTCircuit.singleLayer L₁).append (CNOTCircuit.singleLayer L₂)
  refine ⟨C12.append Cz, ?_, ?_, ?_⟩
  · rw [CNOTCircuit.depth_append, CNOTCircuit.depth_append, CNOTCircuit.depth_singleLayer,
      CNOTCircuit.depth_singleLayer]
    omega
  · intro a b
    have hrew : (C12.append Cz).toMatrix * Matrix.fromBlocks A 1 1 0 =
        Cz.toMatrix * Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) (ZMod 2)) 0 (A + 1) 1 := by
      rw [CNOTCircuit.toMatrix_append, CNOTCircuit.toMatrix_append,
        CNOTCircuit.toMatrix_singleLayer, CNOTCircuit.toMatrix_singleLayer, Matrix.mul_assoc,
        hstep2]
    rw [hrew, Matrix.mul_apply, Fintype.sum_sum_type]
    have h1 : ∑ k : Fin p, Cz.toMatrix (Sum.inl a) (Sum.inl k) *
        Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) (ZMod 2)) 0 (A + 1) 1
          (Sum.inl k) (Sum.inr b) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp
    have h2 : ∑ k : Fin p, Cz.toMatrix (Sum.inl a) (Sum.inr k) *
        Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) (ZMod 2)) 0 (A + 1) 1
          (Sum.inr k) (Sum.inr b) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hCz_tr a k, zero_mul]
    exact (congrArg₂ (· + ·) h1 h2).trans (add_zero 0)
  · intro a b
    have hrew : (C12.append Cz).toMatrix * Matrix.fromBlocks A 1 1 0 =
        Cz.toMatrix * Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) (ZMod 2)) 0 (A + 1) 1 := by
      rw [CNOTCircuit.toMatrix_append, CNOTCircuit.toMatrix_append,
        CNOTCircuit.toMatrix_singleLayer, CNOTCircuit.toMatrix_singleLayer, Matrix.mul_assoc,
        hstep2]
    rw [hrew]
    exact hCz_bl a b

private theorem exists_linear_zeroing_circuit {p : ℕ}
    (B : Matrix (Fin p) (Fin p) (ZMod 2)) :
    ∃ C : CNOTCircuit (⊤ : SimpleGraph (Fin p ⊕ Fin p)),
      C.depth ≤ p ∧
      (∀ a b : Fin p, C.toMatrix (Sum.inl a) (Sum.inr b) = 0) ∧
      (∀ a b : Fin p,
        (C.toMatrix * Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) (ZMod 2)) 0 B
          (1 : Matrix (Fin p) (Fin p) (ZMod 2)))
          (Sum.inr a) (Sum.inl b) = 0) := by
  have hle : ∀ S : Finset (Fin p), S.card ≤ p := fun S ↦
    (Finset.card_le_univ S).trans (by rw [Fintype.card_fin])
  obtain ⟨C, hd, hC⟩ := exists_bipartite_lower_circuit B (fun _ ↦ hle _) (fun _ ↦ hle _)
  refine ⟨C, hd, ?_, ?_⟩
  · intro a b; rw [hC]; simp
  · intro a b
    rw [hC, fromBlocks_lower_mul]
    simp [zmod2_add_self]

/-! ## Properties 1–4 (`main.tex:1108-1133`) -/

/-- **Property 1 (`main.tex:1108`)**: with all-to-all connectivity between two `p`-qubit blocks,
Problem 1 can be solved in depth at most `1 + p`. -/
theorem allToAll_solvesProblem1_linear (p : ℕ) :
    SolvesProblem1 (⊤ : SimpleGraph (Fin p ⊕ Fin p)) (1 + p) :=
  solvesProblem1_top_of_zeroing exists_linear_zeroing_circuit

/-- **Property 2 (`main.tex:1117`)**: with all-to-all connectivity between two `p`-qubit blocks,
Problem 1 can be solved in depth at most `3 + p / 2 + Nat.clog 2 p`. -/
theorem allToAll_solvesProblem1_improved (p : ℕ) :
    SolvesProblem1 (⊤ : SimpleGraph (Fin p ⊕ Fin p)) (3 + p / 2 + Nat.clog 2 p) := by
  have h := solvesProblem1_top_of_zeroing (p := p) exists_improved_zeroing_circuit
  exact h.mono_depth (by omega)

/-- **Property 3 (`main.tex:1129`)**: with all-to-all connectivity between two `p`-qubit blocks,
Problem 2 can be solved in depth at most `2 + p`. -/
theorem allToAll_solvesProblem2_linear (p : ℕ) :
    SolvesProblem2 (⊤ : SimpleGraph (Fin p ⊕ Fin p)) (2 + p) :=
  solvesProblem2_top_of_zeroing exists_linear_zeroing_circuit

/-- **Property 4 (`main.tex:1132`)**: with all-to-all connectivity between two `p`-qubit blocks,
Problem 2 can be solved in depth at most `4 + p / 2 + Nat.clog 2 p`. -/
theorem allToAll_solvesProblem2_improved (p : ℕ) :
    SolvesProblem2 (⊤ : SimpleGraph (Fin p ⊕ Fin p)) (4 + p / 2 + Nat.clog 2 p) := by
  have h := solvesProblem2_top_of_zeroing (p := p) exists_improved_zeroing_circuit
  exact h.mono_depth (by omega)

/-! ## Embedding Helpers on `allToAllBlockLineGraph m p` -/

private def allToAllPairHom {m p : ℕ} (i : Fin m) (hi : i.val + 1 < m) :
    (⊤ : SimpleGraph (Fin p ⊕ Fin p)) →g allToAllBlockLineGraph m p where
  toFun := Sum.elim (fun a ↦ (i, a)) (fun a ↦ (⟨i.val + 1, hi⟩, a))
  map_rel' := by
    rintro (a | a) (b | b) h
    · rw [allToAllBlockLineGraph_adj]
      exact ⟨fun heq ↦ h (congrArg Sum.inl (congrArg Prod.snd heq)), Or.inl rfl⟩
    · rw [allToAllBlockLineGraph_adj]
      exact ⟨fun heq ↦ by have := congrArg (fun x ↦ x.1.val) heq; dsimp at this; omega,
        Or.inr (Or.inl rfl)⟩
    · rw [allToAllBlockLineGraph_adj]
      exact ⟨fun heq ↦ by have := congrArg (fun x ↦ x.1.val) heq; dsimp at this; omega,
        Or.inr (Or.inr rfl)⟩
    · rw [allToAllBlockLineGraph_adj]
      exact ⟨fun heq ↦ h (congrArg Sum.inr (congrArg Prod.snd heq)), Or.inl rfl⟩

private theorem allToAllPairHom_injective {m p : ℕ} (i : Fin m) (hi : i.val + 1 < m) :
    Function.Injective (allToAllPairHom (p := p) i hi) := by
  rintro (a | a) (b | b) h
  · exact congrArg Sum.inl (congrArg Prod.snd h)
  · exfalso; have := congrArg (fun x ↦ x.1.val) h; dsimp [allToAllPairHom] at this; omega
  · exfalso; have := congrArg (fun x ↦ x.1.val) h; dsimp [allToAllPairHom] at this; omega
  · exact congrArg Sum.inr (congrArg Prod.snd h)

private theorem allToAllBlockLineGraph_hasPairProblem1 {m p d₁ : ℕ}
    (h1 : SolvesProblem1 (⊤ : SimpleGraph (Fin p ⊕ Fin p)) d₁) :
    HasPairProblem1 (allToAllBlockLineGraph m p) d₁ :=
  hasPairProblem1_iff.mpr fun i hi ↦
    ⟨⊤, allToAllPairHom i hi, allToAllPairHom_injective i hi, fun _ ↦ rfl, fun _ ↦ rfl, h1⟩

private theorem allToAllBlockLineGraph_hasPairProblem2 {m p d₂ : ℕ}
    (h2 : SolvesProblem2 (⊤ : SimpleGraph (Fin p ⊕ Fin p)) d₂) :
    HasPairProblem2 (allToAllBlockLineGraph m p) d₂ :=
  hasPairProblem2_iff.mpr fun i hi ↦
    ⟨⊤, allToAllPairHom i hi, allToAllPairHom_injective i hi, fun _ ↦ rfl, fun _ ↦ rfl, h2⟩

private theorem allToAllBlockLineGraph_hasBlockProblem3 (m p : ℕ) :
    HasBlockProblem3 (allToAllBlockLineGraph m p) (2 * p + 6) := by
  rw [hasBlockProblem3_iff]
  intro i
  let ψ : (⊤ : SimpleGraph (Fin p)) →g allToAllBlockLineGraph m p :=
    { toFun := fun a ↦ (i, a)
      map_rel' := fun {a b} hab ↦
        allToAllBlockLineGraph_adj.mpr ⟨fun h ↦ hab (congrArg Prod.snd h), Or.inl rfl⟩ }
  exact ⟨⊤, ψ, fun _ _ h ↦ congrArg Prod.snd h, fun _ ↦ rfl, solvesProblem3_top p⟩

/-! ## Theorems 2 and 3 (`main.tex:1141-1155`) -/

/-- **Theorem 2 (`main.tex:1141`)**, exact integer depth form: on `m` blocks of `p` qubits arranged
on a line with all-to-all connectivity within and between consecutive blocks, every invertible
linear operator can be synthesized in depth at most `m * (2 * p + 3) + 2 * p + 6`. -/
theorem allToAll_blockLine_depth_linear (m p : ℕ)
    (A : Matrix (Fin m × Fin p) (Fin m × Fin p) (ZMod 2)) (hA : IsUnit A) :
    Synthesizes (allToAllBlockLineGraph m p) (m * (2 * p + 3) + 2 * p + 6) A := by
  have h := block_synthesis_depth
    (allToAllBlockLineGraph_hasPairProblem1 (m := m) (allToAll_solvesProblem1_linear p))
    (allToAllBlockLineGraph_hasPairProblem2 (m := m) (allToAll_solvesProblem2_linear p))
    (allToAllBlockLineGraph_hasBlockProblem3 m p) A hA
  exact h.mono_depth (by
    have hsum : 1 + p + (2 + p) = 2 * p + 3 := by omega
    rw [hsum]; omega)

/-- **Theorem 2 (`main.tex:1141`)**, real-valued asymptotic form: for `0 < p` and `n = m * p`,
every invertible linear operator can be synthesized on `allToAllBlockLineGraph m p` by a circuit
of depth `≤ (2 + 3 / p) * n + 2 * p + 6`. -/
theorem allToAll_blockLine_depth_linear_real (m p : ℕ) (hp : 0 < p)
    (A : Matrix (Fin m × Fin p) (Fin m × Fin p) (ZMod 2)) (hA : IsUnit A) :
    ∃ C : CNOTCircuit (allToAllBlockLineGraph m p),
      C.toMatrix = A ∧
      (C.depth : ℝ) ≤ (2 + 3 / (p : ℝ)) * ((m * p : ℕ) : ℝ) + 2 * (p : ℝ) + 6 := by
  obtain ⟨C, hd, hmat⟩ := synthesizes_iff.mp (allToAll_blockLine_depth_linear m p A hA)
  refine ⟨C, hmat, ?_⟩
  have hle : (C.depth : ℝ) ≤ ((m * (2 * p + 3) + 2 * p + 6 : ℕ) : ℝ) := by exact_mod_cast hd
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hp)
  have heq : ((m * (2 * p + 3) + 2 * p + 6 : ℕ) : ℝ) =
      (2 + 3 / (p : ℝ)) * ((m * p : ℕ) : ℝ) + 2 * (p : ℝ) + 6 := by
    push_cast
    field_simp [hpR]
  linarith

/-- **Theorem 3 (`main.tex:1149`)**, exact integer depth form: on `m` blocks of `p` qubits arranged
on a line with all-to-all connectivity within and between consecutive blocks, every invertible
linear operator can be synthesized in depth at most
`m * (7 + 2 * (p / 2) + 2 * Nat.clog 2 p) + 2 * p + 6`. -/
theorem allToAll_blockLine_depth_improved (m p : ℕ)
    (A : Matrix (Fin m × Fin p) (Fin m × Fin p) (ZMod 2)) (hA : IsUnit A) :
    Synthesizes (allToAllBlockLineGraph m p)
      (m * (7 + 2 * (p / 2) + 2 * Nat.clog 2 p) + 2 * p + 6) A := by
  have h := block_synthesis_depth
    (allToAllBlockLineGraph_hasPairProblem1 (m := m) (allToAll_solvesProblem1_improved p))
    (allToAllBlockLineGraph_hasPairProblem2 (m := m) (allToAll_solvesProblem2_improved p))
    (allToAllBlockLineGraph_hasBlockProblem3 m p) A hA
  exact h.mono_depth (by
    have hsum : 3 + p / 2 + Nat.clog 2 p + (4 + p / 2 + Nat.clog 2 p) =
        7 + 2 * (p / 2) + 2 * Nat.clog 2 p := by omega
    rw [hsum]; omega)

/-- **Theorem 3 (`main.tex:1149`)**, real-valued asymptotic form: for `0 < p` and `n = m * p`,
every invertible linear operator can be synthesized on `allToAllBlockLineGraph m p` by a circuit
of depth `≤ (1 + 7 / p + 2 * ⌈log₂ p⌉ / p) * n + 2 * p + 6`. -/
theorem allToAll_blockLine_depth_improved_real (m p : ℕ) (hp : 0 < p)
    (A : Matrix (Fin m × Fin p) (Fin m × Fin p) (ZMod 2)) (hA : IsUnit A) :
    ∃ C : CNOTCircuit (allToAllBlockLineGraph m p),
      C.toMatrix = A ∧
      (C.depth : ℝ) ≤
        (1 + 7 / (p : ℝ) + 2 * (Nat.clog 2 p : ℝ) / (p : ℝ)) * ((m * p : ℕ) : ℝ) +
          2 * (p : ℝ) + 6 := by
  obtain ⟨C, hd, hmat⟩ := synthesizes_iff.mp (allToAll_blockLine_depth_improved m p A hA)
  refine ⟨C, hmat, ?_⟩
  have h2div : 2 * (p / 2) ≤ p := Nat.mul_div_le p 2
  have hnat : C.depth ≤ m * (7 + p + 2 * Nat.clog 2 p) + 2 * p + 6 :=
    hd.trans (by
      have h1 : 7 + 2 * (p / 2) + 2 * Nat.clog 2 p ≤ 7 + p + 2 * Nat.clog 2 p := by omega
      have h2 := Nat.mul_le_mul_left m h1
      omega)
  have hle : (C.depth : ℝ) ≤ ((m * (7 + p + 2 * Nat.clog 2 p) + 2 * p + 6 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hp)
  have heq : ((m * (7 + p + 2 * Nat.clog 2 p) + 2 * p + 6 : ℕ) : ℝ) =
      (1 + 7 / (p : ℝ) + 2 * (Nat.clog 2 p : ℝ) / (p : ℝ)) * ((m * p : ℕ) : ℝ) +
        2 * (p : ℝ) + 6 := by
    push_cast
    field_simp [hpR]
    ring
  linarith

end Papers.arxiv_2303_07302

end
