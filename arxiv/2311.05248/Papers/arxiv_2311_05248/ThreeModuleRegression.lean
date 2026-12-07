module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianjin Li, "A General Space of Belief
   Updates for Model Misspecification in Bayesian Networks", arXiv:2311.05248 (v1),
   https://arxiv.org/abs/2311.05248. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05248.CutPosterior

/-!
# Three-Module Tilde-Conditioning Regression Witness

This module provides a 3-module Bayesian network regression witness verifying that
`moduleCondDensity` and `tildeCutPosteriorDensity` in `Papers.arxiv_2311_05248.CutPosterior`
preserve distinct module-indexed tilde copies `θ̃` during Algorithm 2 marginalization
(`main.tex:218-230` of Tianjin Li, *A General Space of Belief Updates for Model Misspecification in
Bayesian Networks*, `arXiv:2311.05248v1`).

## Main declarations

- `Papers.arxiv_2311_05248.threeModDigraph`, `Papers.arxiv_2311_05248.threeModDataNodes`,
  `Papers.arxiv_2311_05248.threeModPartition`, `Papers.arxiv_2311_05248.threeModOrdering`:
  5-vertex 3-module DAG and partition `{{2}, {3}, {4}}`.
- `Papers.arxiv_2311_05248.threeModDecisionZero`, `Papers.arxiv_2311_05248.threeModDecisionSet`:
  decision structure where module `{4}` conditions on `{3}`'s tilde copy of `θ = 0`.
- `Papers.arxiv_2311_05248.threeModCPT`,
  `Papers.arxiv_2311_05248.isCondProbTableFamily_threeModCPT`: non-degenerate Boolean CPT family.
- `Papers.arxiv_2311_05248.threeMod_condDensity_B2_sum_eq_one`,
  `Papers.arxiv_2311_05248.threeMod_tildeCutPosterior_sum_eq_one`: conditional factor and
  full tilde-cut posterior normalization regression theorems.

## Source correspondence

- `main.tex` (`arXiv:2311.05248v1`):
  - Algorithm 2 conditional factorization (`main.tex:218-230`):
    `threeMod_condDensity_B2_sum_eq_one`, `threeMod_tildeCutPosterior_sum_eq_one`.
-/

public section

namespace Papers.arxiv_2311_05248

open scoped BigOperators

section ThreeModuleTildeRegression

private def piSingletonEquiv {V : Type*} {α : V → Type*}
    (s : Finset V) (a₀ : V) (hs : s = {a₀}) :
    α a₀ ≃ ∀ v : s, α v.1 where
  toFun a v :=
    have hv : v.1 = a₀ := Finset.mem_singleton.mp (hs ▸ v.2)
    hv.symm ▸ a
  invFun f := f ⟨a₀, hs ▸ Finset.mem_singleton_self a₀⟩
  left_inv _ := by subst hs; rfl
  right_inv f := funext fun ⟨v, hv⟩ ↦ by
    subst hs
    rcases Finset.mem_singleton.mp hv with rfl
    rfl

private lemma piSingletonEquiv_apply {V : Type*} {α : V → Type*}
    {s : Finset V} {a₀ : V} (hs : s = {a₀}) (a : α a₀) (ha : a₀ ∈ s) :
    piSingletonEquiv s a₀ hs a ⟨a₀, ha⟩ = a := by
  subst hs; simp [piSingletonEquiv]

private def castParamDecision {m n : ℕ} [NeZero m] [NeZero n] (h : m = n)
    (d : ParamDecision m) : ParamDecision n := by
  subst h; exact d

private lemma castParamDecision_graph {m n : ℕ} [NeZero m] [NeZero n] (h : m = n)
    (d : ParamDecision m) (a b : Fin n) :
    (castParamDecision h d).graph.Adj a b ↔
      d.graph.Adj (Fin.cast h.symm a) (Fin.cast h.symm b) := by
  subst h; rfl

private lemma castParamDecision_keepIdx {m n : ℕ} [NeZero m] [NeZero n] (h : m = n)
    (d : ParamDecision m) :
    (castParamDecision h d).keepIdx = Fin.cast h d.keepIdx := by
  subst h; rfl

private lemma castParamDecision_updateVerts {m n : ℕ} [NeZero m] [NeZero n] (h : m = n)
    (d : ParamDecision m) (k : Fin n) :
    k ∈ (castParamDecision h d).updateVerts ↔ Fin.cast h.symm k ∈ d.updateVerts := by
  subst h; rfl

private lemma castParamDecision_condVerts {m n : ℕ} [NeZero m] [NeZero n] (h : m = n)
    (d : ParamDecision m) (k : Fin n) :
    k ∈ (castParamDecision h d).condVerts ↔ Fin.cast h.symm k ∈ d.condVerts := by
  subst h; rfl

/-- 5-vertex 3-module DAG (`0:θ, 1:ϕ, 2:X₁, 3:X₂, 4:X₃`) with edges `0→2, 0→3, 0→4, 1→4`,
so three modules share `θ = 0` and module `{4}` can condition on `{3}`'s tilde copy `θ̃`. -/
def threeModDigraph : Digraph (Fin 5) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 4) ∨ (u = 1 ∧ v = 4)

/-- Observed data nodes `{2, 3, 4}` for the 3-module tilde-conditioning regression model. -/
def threeModDataNodes : Finset (Fin 5) := {2, 3, 4}

/-- 3-block partition `{{2}, {3}, {4}}` of `threeModDataNodes`. -/
def threeModPartition : Finpartition threeModDataNodes where
  parts := {({2} : Finset (Fin 5)), ({3} : Finset (Fin 5)), ({4} : Finset (Fin 5))}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | decide
  sup_parts := by
    ext v
    simp only [Finset.mem_sup, id_eq, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left]
    fin_cases v <;> decide
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_singleton]
    exact not_or.mpr ⟨by decide, not_or.mpr ⟨by decide, by decide⟩⟩

private lemma threeModPartition_parts :
    threeModPartition.parts =
      {({2} : Finset (Fin 5)), ({3} : Finset (Fin 5)), ({4} : Finset (Fin 5))} := rfl

/-- First block `{2}` (`X₁`) in `threeModPartition.parts`. -/
def threeModB0 : threeModPartition.parts :=
  ⟨{2}, by rw [threeModPartition_parts]; exact Finset.mem_insert_self _ _⟩

/-- Second block `{3}` (`X₂`) in `threeModPartition.parts`. -/
def threeModB1 : threeModPartition.parts :=
  ⟨{3}, by
    rw [threeModPartition_parts]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩

/-- Third block `{4}` (`X₃`) in `threeModPartition.parts`. -/
def threeModB2 : threeModPartition.parts :=
  ⟨{4}, by
    rw [threeModPartition_parts]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

private lemma threeModB0_ne_B1 : threeModB0 ≠ threeModB1 := fun h ↦
  (by decide : ({2} : Finset (Fin 5)) ≠ {3}) (congrArg Subtype.val h)

private lemma threeModB0_ne_B2 : threeModB0 ≠ threeModB2 := fun h ↦
  (by decide : ({2} : Finset (Fin 5)) ≠ {4}) (congrArg Subtype.val h)

private lemma threeModB1_ne_B2 : threeModB1 ≠ threeModB2 := fun h ↦
  (by decide : ({3} : Finset (Fin 5)) ≠ {4}) (congrArg Subtype.val h)

private lemma threeModPart_cases (B : threeModPartition.parts) :
    B = threeModB0 ∨ B = threeModB1 ∨ B = threeModB2 := by
  have hB : B.1 ∈ ({({2} : Finset (Fin 5)), ({3} : Finset (Fin 5)),
      ({4} : Finset (Fin 5))} : Finset (Finset (Fin 5))) := threeModPartition_parts ▸ B.2
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hB
  rcases hB with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Subtype.ext h))

private lemma card_threeModPartition_parts : Fintype.card threeModPartition.parts = 3 := by
  rw [Fintype.card_coe, threeModPartition_parts]; decide

/-- Linear ordering `[threeModB0, threeModB1, threeModB2]` for `threeModPartition`. -/
noncomputable def threeModOrdering :
    Fin (Fintype.card threeModPartition.parts) ≃ threeModPartition.parts :=
  (Fin.castOrderIso card_threeModPartition_parts).toEquiv.trans
    { toFun := fun i ↦ if i = 0 then threeModB0 else if i = 1 then threeModB1 else threeModB2
      invFun := fun B ↦ if B = threeModB0 then 0 else if B = threeModB1 then 1 else 2
      left_inv := fun i ↦ by
        fin_cases i <;> simp [threeModB0_ne_B1.symm, threeModB0_ne_B2.symm, threeModB1_ne_B2.symm]
      right_inv := fun B ↦ by
        rcases threeModPart_cases B with rfl | rfl | rfl
        · simp
        · simp [threeModB0_ne_B1.symm]
        · simp [threeModB0_ne_B2.symm, threeModB1_ne_B2.symm] }

private lemma threeModOrdering_apply_zero :
    threeModOrdering (Fin.cast card_threeModPartition_parts.symm 0) = threeModB0 := by
  dsimp only [threeModOrdering]; simp

private lemma threeModOrdering_apply_one :
    threeModOrdering (Fin.cast card_threeModPartition_parts.symm 1) = threeModB1 := by
  dsimp only [threeModOrdering]; simp

private lemma threeModOrdering_apply_two :
    threeModOrdering (Fin.cast card_threeModPartition_parts.symm 2) = threeModB2 := by
  dsimp only [threeModOrdering]; simp

private lemma threeMod_adj_0_4 : threeModDigraph.Adj 0 4 := by
  dsimp only [threeModDigraph]; decide

private lemma threeMod_adj_1_4 : threeModDigraph.Adj 1 4 := by
  dsimp only [threeModDigraph]; decide

private lemma threeMod_target_mem {u w : Fin 5} (huw : threeModDigraph.Adj u w) :
    w ∈ threeModDataNodes := by
  dsimp only [threeModDigraph] at huw
  fin_cases u <;> fin_cases w <;> revert huw <;> decide

private lemma threeMod_reach_eq {w Y : Fin 5} (hw : w ∈ threeModDataNodes)
    (h : Relation.ReflTransGen threeModDigraph.Adj w Y) : w = Y := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨u, hwu, -⟩
  · rfl
  · exfalso
    dsimp only [threeModDigraph] at hwu
    have hw' : w = 2 ∨ w = 3 ∨ w = 4 := by fin_cases w <;> revert hw <;> decide
    rcases hw' with rfl | rfl | rfl <;> fin_cases u <;> revert hwu <;> decide

private lemma mem_moduleVertices_threeMod_iff {B : Finset (Fin 5)} {v : Fin 5} :
    v ∈ moduleVertices threeModDigraph threeModDataNodes B ↔
      v ∈ B ∨ ∃ Y ∈ B, threeModDigraph.Adj v Y := by
  rw [mem_moduleVertices_iff_mem_or_adj_reachableAvoiding]
  constructor
  · rintro (hvB | ⟨w, Y, hYB, hvw, hreach⟩)
    · exact Or.inl hvB
    · obtain ⟨q, -⟩ := TauCeti.reachableAvoiding_def.mp hreach
      have hrt := Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q⟩
      have hwY : w = Y := threeMod_reach_eq (threeMod_target_mem hvw) hrt
      exact Or.inr ⟨Y, hYB, hwY ▸ hvw⟩
  · rintro (hvB | ⟨Y, hYB, hvY⟩)
    · exact Or.inl hvB
    · exact Or.inr ⟨Y, Y, hYB, hvY, TauCeti.reachableAvoiding_def.mpr ⟨.nil Y, fun z hz ↦ by
        rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hz; subst hz; simp [hYB]⟩⟩

private lemma moduleVertices_threeModB0 :
    moduleVertices threeModDigraph threeModDataNodes threeModB0.1 = {0, 2} := by
  ext v
  rw [mem_moduleVertices_threeMod_iff]
  dsimp only [threeModB0, threeModDigraph]
  fin_cases v <;> decide

private lemma moduleVertices_threeModB1 :
    moduleVertices threeModDigraph threeModDataNodes threeModB1.1 = {0, 3} := by
  ext v
  rw [mem_moduleVertices_threeMod_iff]
  dsimp only [threeModB1, threeModDigraph]
  fin_cases v <;> decide

private lemma moduleVertices_threeModB2 :
    moduleVertices threeModDigraph threeModDataNodes threeModB2.1 = {0, 1, 4} := by
  ext v
  rw [mem_moduleVertices_threeMod_iff]
  dsimp only [threeModB2, threeModDigraph]
  fin_cases v <;> decide

private lemma moduleActiveVars_threeModB0 :
    moduleActiveVars threeModDigraph threeModDataNodes threeModB0.1 = {0, 2} := by
  ext v
  rw [mem_moduleActiveVars_iff]
  have hvB : threeModB0.1 = {2} := rfl
  rw [moduleVertices_threeModB0, hvB]
  fin_cases v <;> decide

private lemma moduleActiveVars_threeModB1 :
    moduleActiveVars threeModDigraph threeModDataNodes threeModB1.1 = {0, 3} := by
  ext v
  rw [mem_moduleActiveVars_iff]
  have hvB : threeModB1.1 = {3} := rfl
  rw [moduleVertices_threeModB1, hvB]
  fin_cases v <;> decide

private lemma moduleActiveVars_threeModB2 :
    moduleActiveVars threeModDigraph threeModDataNodes threeModB2.1 = {0, 1, 4} := by
  ext v
  rw [mem_moduleActiveVars_iff]
  have hvB : threeModB2.1 = {4} := rfl
  rw [moduleVertices_threeModB2, hvB]
  fin_cases v <;> decide

private lemma threeMod_moduleSetOfParam_zero :
    moduleSetOfParam threeModDigraph threeModDataNodes threeModPartition 0 = Finset.univ := by
  ext B
  simp only [mem_moduleSetOfParam_iff, Finset.mem_univ, iff_true]
  rcases threeModPart_cases B with rfl | rfl | rfl
  · rw [moduleVertices_threeModB0]; decide
  · rw [moduleVertices_threeModB1]; decide
  · rw [moduleVertices_threeModB2]; decide

private lemma threeMod_card_zero :
    (moduleSetOfParam threeModDigraph threeModDataNodes threeModPartition 0).card = 3 := by
  rw [threeMod_moduleSetOfParam_zero, Finset.card_univ, card_threeModPartition_parts]

private lemma threeMod_moduleSetOfParam_one :
    moduleSetOfParam threeModDigraph threeModDataNodes threeModPartition 1 = {threeModB2} := by
  ext B
  rw [mem_moduleSetOfParam_iff, Finset.mem_singleton]
  rcases threeModPart_cases B with rfl | rfl | rfl
  · rw [moduleVertices_threeModB0]
    exact ⟨fun h ↦ by simp at h, fun h ↦ absurd h threeModB0_ne_B2⟩
  · rw [moduleVertices_threeModB1]
    exact ⟨fun h ↦ by simp at h, fun h ↦ absurd h threeModB1_ne_B2⟩
  · rw [moduleVertices_threeModB2]
    exact ⟨fun _ ↦ rfl, fun _ ↦ by decide⟩

private lemma threeMod_card_one :
    (moduleSetOfParam threeModDigraph threeModDataNodes threeModPartition 1).card = 1 := by
  rw [threeMod_moduleSetOfParam_one, Finset.card_singleton]

private lemma threeMod_isolatedParams_empty :
    isolatedParams threeModDigraph threeModDataNodes threeModPartition = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro θ hθ
  rw [mem_isolatedParams_iff] at hθ
  have hθ_cases : θ = 0 ∨ θ = 1 ∨ θ = 2 ∨ θ = 3 ∨ θ = 4 := by fin_cases θ <;> simp
  rcases hθ_cases with rfl | rfl | rfl | rfl | rfl
  · rw [threeMod_card_zero] at hθ; omega
  · rw [threeMod_card_one] at hθ; omega
  · exact absurd (by decide : (2 : Fin 5) ∈ threeModDataNodes) hθ.1
  · exact absurd (by decide : (3 : Fin 5) ∈ threeModDataNodes) hθ.1
  · exact absurd (by decide : (4 : Fin 5) ∈ threeModDataNodes) hθ.1

private lemma strictMono_fin3_eq_id (h : Fin 3 → Fin 3) (hmono : StrictMono h) (k : Fin 3) :
    h k = k := by
  have h01 : (h 0).1 < (h 1).1 := hmono (by decide : (0 : Fin 3) < 1)
  have h12 : (h 1).1 < (h 2).1 := hmono (by decide : (1 : Fin 3) < 2)
  have hb2 : (h 2).1 < 3 := (h 2).isLt
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;> exact Fin.ext (by omega)

private lemma threeMod_paramModuleAt_zero (k : Fin 3) :
    paramModuleAt threeModDigraph threeModDataNodes threeModPartition threeModOrdering 0
        (Fin.cast threeMod_card_zero.symm k) =
      threeModOrdering (Fin.cast card_threeModPartition_parts.symm k) := by
  let h : Fin 3 → Fin 3 := fun i ↦
    Fin.cast card_threeModPartition_parts
      (threeModOrdering.symm (paramModuleAt threeModDigraph threeModDataNodes threeModPartition
        threeModOrdering 0 (Fin.cast threeMod_card_zero.symm i)))
  have hmono : StrictMono h := fun a b hab ↦
    (paramModuleAt_strictMono threeModDigraph threeModDataNodes threeModPartition
      threeModOrdering 0).mp hab
  have hk := strictMono_fin3_eq_id h hmono k
  have hk'' : threeModOrdering.symm (paramModuleAt threeModDigraph threeModDataNodes
      threeModPartition threeModOrdering 0 (Fin.cast threeMod_card_zero.symm k)) =
      Fin.cast card_threeModPartition_parts.symm k :=
    Fin.ext (congrArg Fin.val hk)
  simpa only [Equiv.apply_symm_apply] using congrArg threeModOrdering hk''

private lemma threeMod_paramModuleRank_zero_B0 :
    let _ : NeZero (moduleSetOfParam threeModDigraph threeModDataNodes threeModPartition 0).card :=
      ⟨by rw [threeMod_card_zero]; omega⟩
    paramModuleRank threeModDigraph threeModDataNodes threeModPartition threeModOrdering 0
      (threeMod_moduleSetOfParam_zero ▸ Finset.mem_univ threeModB0) =
      Fin.cast threeMod_card_zero.symm 0 := by
  apply paramModuleAt_injective threeModDigraph threeModDataNodes threeModPartition threeModOrdering
    0
  rw [paramModuleAt_paramModuleRank, threeMod_paramModuleAt_zero, threeModOrdering_apply_zero]

private lemma threeMod_paramModuleRank_zero_B1 :
    let _ : NeZero (moduleSetOfParam threeModDigraph threeModDataNodes threeModPartition 0).card :=
      ⟨by rw [threeMod_card_zero]; omega⟩
    paramModuleRank threeModDigraph threeModDataNodes threeModPartition threeModOrdering 0
      (threeMod_moduleSetOfParam_zero ▸ Finset.mem_univ threeModB1) =
      Fin.cast threeMod_card_zero.symm 1 := by
  apply paramModuleAt_injective threeModDigraph threeModDataNodes threeModPartition threeModOrdering
    0
  rw [paramModuleAt_paramModuleRank, threeMod_paramModuleAt_zero, threeModOrdering_apply_one]

private lemma threeMod_paramModuleRank_zero_B2 :
    let _ : NeZero (moduleSetOfParam threeModDigraph threeModDataNodes threeModPartition 0).card :=
      ⟨by rw [threeMod_card_zero]; omega⟩
    paramModuleRank threeModDigraph threeModDataNodes threeModPartition threeModOrdering 0
      (threeMod_moduleSetOfParam_zero ▸ Finset.mem_univ threeModB2) =
      Fin.cast threeMod_card_zero.symm 2 := by
  apply paramModuleAt_injective threeModDigraph threeModDataNodes threeModPartition threeModOrdering
    0
  rw [paramModuleAt_paramModuleRank, threeMod_paramModuleAt_zero, threeModOrdering_apply_two]

/-- 3-module `ParamDecision` for `θ = 0`: update main `θ` in `B0` (`0`), introduce a tilde copy
`θ̃` in `B1` (`1`), and condition `B2` (`2`) on `B1`'s tilde copy (`edge 2 ↔ 1`). -/
def threeModDecisionZero : ParamDecision 3 where
  graph :=
    { Adj := fun i j ↦ (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 2)
      symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
      loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩ }
  updateVerts := {0, 1}
  condVerts := {2}
  keepIdx := 0
  isBipartiteWith :=
    { disjoint := by simp
      mem_of_adj := fun {a b} hab ↦ by fin_cases a <;> fin_cases b <;> simp_all }
  disjoint_verts := by decide
  union_eq_univ := by decide
  zero_mem := by decide
  keepIdx_mem := by decide
  unique_neighbor := fun i hi ↦ by
    have hi2 : i = 2 := Finset.mem_singleton.mp hi
    subst hi2
    exact ⟨1, by decide, fun j hj ↦ by fin_cases j <;> simp_all⟩
  neighbor_lt := fun i hi j hj ↦ by
    have hi2 : i = 2 := Finset.mem_singleton.mp hi
    subst hi2
    fin_cases j <;> simp_all

/-- Full `DecisionSet` on `threeModPartition` assigning `threeModDecisionZero` to `θ = 0`. -/
noncomputable def threeModDecisionSet :
    DecisionSet threeModDigraph threeModDataNodes threeModPartition := fun θ _ _ ↦
  if h : θ = 0 then
    castParamDecision (by rw [h]; exact threeMod_card_zero.symm) threeModDecisionZero
  else
    { graph := ⊥
      updateVerts := Finset.univ
      condVerts := ∅
      keepIdx := 0
      isBipartiteWith := ⟨by simp, fun _ _ h ↦ False.elim h⟩
      disjoint_verts := Finset.disjoint_empty_right _
      union_eq_univ := by simp
      zero_mem := Finset.mem_univ _
      keepIdx_mem := Finset.mem_univ _
      unique_neighbor := fun i hi ↦ by simp at hi
      neighbor_lt := fun i hi ↦ by simp at hi }

private lemma threeMod_zero_notMem_data : (0 : Fin 5) ∉ threeModDataNodes := by
  dsimp only [threeModDataNodes]; decide

private lemma threeMod_one_notMem_data : (1 : Fin 5) ∉ threeModDataNodes := by
  dsimp only [threeModDataNodes]; decide

private lemma threeMod_sets :
    moduleUpdateSet threeModDigraph threeModDataNodes threeModPartition threeModOrdering
        threeModDecisionSet threeModB0 = {0} ∧
      moduleTildeSet threeModDigraph threeModDataNodes threeModPartition threeModOrdering
        threeModDecisionSet threeModB0 = ∅ ∧
      moduleCondParams threeModDigraph threeModDataNodes threeModPartition threeModOrdering
        threeModDecisionSet threeModB0 = ∅ ∧
      moduleUpdateSet threeModDigraph threeModDataNodes threeModPartition threeModOrdering
        threeModDecisionSet threeModB1 = ∅ ∧
      moduleTildeSet threeModDigraph threeModDataNodes threeModPartition threeModOrdering
        threeModDecisionSet threeModB1 = {0} ∧
      moduleCondParams threeModDigraph threeModDataNodes threeModPartition threeModOrdering
        threeModDecisionSet threeModB1 = ∅ ∧
      moduleUpdateSet threeModDigraph threeModDataNodes threeModPartition threeModOrdering
        threeModDecisionSet threeModB2 = {1} ∧
      moduleTildeSet threeModDigraph threeModDataNodes threeModPartition threeModOrdering
        threeModDecisionSet threeModB2 = ∅ ∧
      moduleCondParams threeModDigraph threeModDataNodes threeModPartition threeModOrdering
        threeModDecisionSet threeModB2 = {0} := by
  let _ : NeZero (moduleSetOfParam threeModDigraph threeModDataNodes threeModPartition 0).card :=
    ⟨by rw [threeMod_card_zero]; omega⟩
  let _ : NeZero (moduleSetOfParam threeModDigraph threeModDataNodes threeModPartition 1).card :=
    ⟨by rw [threeMod_card_one]; omega⟩
  have hmem0 : ∀ B : threeModPartition.parts,
      (0 : Fin 5) ∈ moduleVertices threeModDigraph threeModDataNodes B.1 := fun B ↦ by
    rcases threeModPart_cases B with rfl | rfl | rfl
    · rw [moduleVertices_threeModB0]; decide
    · rw [moduleVertices_threeModB1]; decide
    · rw [moduleVertices_threeModB2]; decide
  have hkeep0 : (threeModDecisionSet 0 threeMod_zero_notMem_data).keepIdx =
      Fin.cast threeMod_card_zero.symm 0 := by
    dsimp only [threeModDecisionSet]
    simp only [↓reduceDIte, castParamDecision_keepIdx]; rfl
  have hU0 : ∀ k, k ∈ (threeModDecisionSet 0 threeMod_zero_notMem_data).updateVerts ↔
      Fin.cast threeMod_card_zero k ∈ ({0, 1} : Finset (Fin 3)) := fun k ↦ by
    dsimp only [threeModDecisionSet]
    simp only [↓reduceDIte, castParamDecision_updateVerts]; rfl
  have hC0 : ∀ k, k ∈ (threeModDecisionSet 0 threeMod_zero_notMem_data).condVerts ↔
      Fin.cast threeMod_card_zero k ∈ ({2} : Finset (Fin 3)) := fun k ↦ by
    dsimp only [threeModDecisionSet]
    simp only [↓reduceDIte, castParamDecision_condVerts]; rfl
  have hkeep1 : (threeModDecisionSet 1 threeMod_one_notMem_data).keepIdx =
      Fin.cast threeMod_card_one.symm 0 := by
    dsimp only [threeModDecisionSet]
    have h10 : (1 : Fin 5) ≠ 0 := by decide
    simp only [dite_eq_right h10]
    exact Fin.ext rfl
  have hr1 : paramModuleRank threeModDigraph threeModDataNodes threeModPartition threeModOrdering 1
      (mem_moduleSetOfParam_iff.mpr (by rw [moduleVertices_threeModB2]; decide)) =
      Fin.cast threeMod_card_one.symm 0 := by
    refine Fin.ext ?_
    have hlt : (paramModuleRank threeModDigraph threeModDataNodes threeModPartition
        threeModOrdering 1
        (mem_moduleSetOfParam_iff.mpr (by rw [moduleVertices_threeModB2]; decide))).1 < 1 :=
      threeMod_card_one ▸ (paramModuleRank threeModDigraph threeModDataNodes threeModPartition
        threeModOrdering 1
        (mem_moduleSetOfParam_iff.mpr (by rw [moduleVertices_threeModB2]; decide))).isLt
    change _ = 0
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext v <;>
    simp only [mem_moduleUpdateSet_iff, mem_moduleTildeSet_iff, mem_moduleCondParams_iff,
      Finset.mem_singleton, Finset.notMem_empty, iff_false]
  · have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by fin_cases v <;> simp
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨hmem0 threeModB0, threeMod_zero_notMem_data,
        threeMod_paramModuleRank_zero_B0.trans hkeep0.symm⟩⟩
    · simp [moduleVertices_threeModB0]
    · exact ⟨fun ⟨_, hX, _⟩ ↦ (hX (by decide)).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun ⟨_, hX, _⟩ ↦ (hX (by decide)).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun ⟨_, hX, _⟩ ↦ (hX (by decide)).elim, fun h ↦ absurd h (by decide)⟩
  · have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by fin_cases v <;> simp
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · rintro ⟨_, _, hne, -⟩
      exact hne (threeMod_paramModuleRank_zero_B0.trans hkeep0.symm)
    · simp [moduleVertices_threeModB0]
    · rintro ⟨_, hX, -⟩; exact hX (by decide)
    · rintro ⟨_, hX, -⟩; exact hX (by decide)
    · rintro ⟨_, hX, -⟩; exact hX (by decide)
  · have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by fin_cases v <;> simp
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · rintro ⟨_, _, hC⟩
      rw [threeMod_paramModuleRank_zero_B0, hC0] at hC
      revert hC; decide
    · simp [moduleVertices_threeModB0]
    · rintro ⟨_, hX, -⟩; exact hX (by decide)
    · rintro ⟨_, hX, -⟩; exact hX (by decide)
    · rintro ⟨_, hX, -⟩; exact hX (by decide)
  · have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by fin_cases v <;> simp
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · rintro ⟨_, _, h⟩
      rw [threeMod_paramModuleRank_zero_B1, hkeep0] at h
      exact absurd (congrArg Fin.val h) (by decide)
    · simp [moduleVertices_threeModB1]
    · rintro ⟨_, hX, -⟩; exact hX (by decide)
    · rintro ⟨_, hX, -⟩; exact hX (by decide)
    · rintro ⟨_, hX, -⟩; exact hX (by decide)
  · have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by fin_cases v <;> simp
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨hmem0 threeModB1, threeMod_zero_notMem_data, ?_, ?_⟩⟩
      · rw [threeMod_paramModuleRank_zero_B1, hkeep0]
        intro h; exact absurd (congrArg Fin.val h) (by decide)
      · rw [threeMod_paramModuleRank_zero_B1, hU0]; decide
    · simp [moduleVertices_threeModB1]
    · exact ⟨fun ⟨_, hX, _⟩ ↦ (hX (by decide)).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun ⟨_, hX, _⟩ ↦ (hX (by decide)).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun ⟨_, hX, _⟩ ↦ (hX (by decide)).elim, fun h ↦ absurd h (by decide)⟩
  · have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by fin_cases v <;> simp
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · rintro ⟨_, _, hC⟩
      rw [threeMod_paramModuleRank_zero_B1, hC0] at hC
      revert hC; decide
    · simp [moduleVertices_threeModB1]
    · rintro ⟨_, hX, -⟩; exact hX (by decide)
    · rintro ⟨_, hX, -⟩; exact hX (by decide)
    · rintro ⟨_, hX, -⟩; exact hX (by decide)
  · have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by fin_cases v <;> simp
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun ⟨_, _, h⟩ ↦ by
          rw [threeMod_paramModuleRank_zero_B2, hkeep0] at h
          exact absurd (congrArg Fin.val h) (by decide),
        fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦
        ⟨by rw [moduleVertices_threeModB2]; decide, threeMod_one_notMem_data,
          hr1.trans hkeep1.symm⟩⟩
    · exact ⟨fun ⟨_, hX, _⟩ ↦ (hX (by decide)).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun ⟨_, hX, _⟩ ↦ (hX (by decide)).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun ⟨_, hX, _⟩ ↦ (hX (by decide)).elim, fun h ↦ absurd h (by decide)⟩
  · have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by fin_cases v <;> simp
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · rintro ⟨_, _, _, hU⟩
      rw [threeMod_paramModuleRank_zero_B2, hU0] at hU
      revert hU; decide
    · rintro ⟨_, _, hne, -⟩
      exact hne (hr1.trans hkeep1.symm)
    · rintro ⟨_, hX, -⟩; exact hX (by decide)
    · rintro ⟨_, hX, -⟩; exact hX (by decide)
    · rintro ⟨_, hX, -⟩; exact hX (by decide)
  · have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by fin_cases v <;> simp
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun _ ↦ rfl, fun _ ↦
        ⟨hmem0 threeModB2, threeMod_zero_notMem_data,
          by rw [threeMod_paramModuleRank_zero_B2, hC0]; decide⟩⟩
    · exact ⟨fun ⟨_, h1X, hC1⟩ ↦ by
          dsimp only [threeModDecisionSet] at hC1
          have h10 : (1 : Fin 5) ≠ 0 := by decide
          simp only [dite_eq_right h10, Finset.notMem_empty] at hC1,
        fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun ⟨_, hX, _⟩ ↦ (hX (by decide)).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun ⟨_, hX, _⟩ ↦ (hX (by decide)).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun ⟨_, hX, _⟩ ↦ (hX (by decide)).elim, fun h ↦ absurd h (by decide)⟩

private lemma threeMod_condSourceModule_B2_zero :
    condSourceModule threeModDigraph threeModDataNodes threeModPartition threeModOrdering
        threeModDecisionSet threeModB2
        (by rw [threeMod_sets.2.2.2.2.2.2.2.2]; exact Finset.mem_singleton_self 0) =
      threeModB1 := by
  have hC : (0 : Fin 5) ∈ moduleCondParams threeModDigraph threeModDataNodes threeModPartition
      threeModOrdering threeModDecisionSet threeModB2 := by
    rw [threeMod_sets.2.2.2.2.2.2.2.2]; exact Finset.mem_singleton_self 0
  have hspec := condSourceModule_spec hC
  let _ : NeZero (moduleSetOfParam threeModDigraph threeModDataNodes threeModPartition 0).card :=
    ⟨by rw [threeMod_card_zero]; omega⟩
  have hr2 : paramModuleRank threeModDigraph threeModDataNodes threeModPartition
        threeModOrdering 0 (mem_moduleSetOfParam_iff.mpr (mem_moduleCondParams_iff.mp hC).1) =
      Fin.cast threeMod_card_zero.symm 2 :=
    threeMod_paramModuleRank_zero_B2
  have hadj := condSourceModule_adj hC
  rcases threeModPart_cases (condSourceModule threeModDigraph threeModDataNodes threeModPartition
      threeModOrdering threeModDecisionSet threeModB2 hC) with h0 | h1 | h2
  · exfalso
    have hrank0 :
        paramModuleRank threeModDigraph threeModDataNodes threeModPartition threeModOrdering 0
          (mem_moduleSetOfParam_iff.mpr hspec.1) =
        paramModuleRank threeModDigraph threeModDataNodes threeModPartition threeModOrdering 0
          (threeMod_moduleSetOfParam_zero ▸ Finset.mem_univ threeModB0) := by
      apply paramModuleAt_injective threeModDigraph threeModDataNodes threeModPartition
        threeModOrdering 0
      rw [paramModuleAt_paramModuleRank, paramModuleAt_paramModuleRank, h0]
    rw [hr2, hrank0, threeMod_paramModuleRank_zero_B0] at hadj
    dsimp only [threeModDecisionSet] at hadj
    simp only [↓reduceDIte, castParamDecision_graph, Fin.cast_cast, Fin.cast_eq_self] at hadj
    dsimp only [threeModDecisionZero] at hadj
    simp [Fin.ext_iff] at hadj
  · exact h1
  · exfalso
    have hlt := hspec.2.1
    rw [h2] at hlt
    exact lt_irrefl _ hlt

private lemma threeMod_allTildePairs :
    allTildePairs threeModDigraph threeModDataNodes threeModPartition threeModOrdering
      threeModDecisionSet = {(threeModB1, 0)} := by
  have hsets := threeMod_sets
  ext p
  rw [mem_allTildePairs_iff, Finset.mem_singleton]
  constructor
  · intro hp
    rcases threeModPart_cases p.1 with h | h | h
    · rw [h] at hp
      change p.2 ∈ moduleTildeSet threeModDigraph threeModDataNodes threeModPartition
        threeModOrdering threeModDecisionSet threeModB0 at hp
      rw [hsets.2.1] at hp; exact False.elim (Finset.notMem_empty _ hp)
    · rw [h] at hp
      change p.2 ∈ moduleTildeSet threeModDigraph threeModDataNodes threeModPartition
        threeModOrdering threeModDecisionSet threeModB1 at hp
      rw [hsets.2.2.2.2.1, Finset.mem_singleton] at hp
      exact Prod.ext h hp
    · rw [h] at hp
      change p.2 ∈ moduleTildeSet threeModDigraph threeModDataNodes threeModPartition
        threeModOrdering threeModDecisionSet threeModB2 at hp
      rw [hsets.2.2.2.2.2.2.2.1] at hp; exact False.elim (Finset.notMem_empty _ hp)
  · intro h
    rw [h]
    change (0 : Fin 5) ∈ moduleTildeSet threeModDigraph threeModDataNodes threeModPartition
      threeModOrdering threeModDecisionSet threeModB1
    rw [hsets.2.2.2.2.1]; exact Finset.mem_singleton_self 0

/-- Asymmetric Boolean CPT family on `threeModDigraph`: `p(θ = true) = 3/4` and `X₃` depends on
both `θ` (`p = 3/4` vs `1/5`) and `ϕ`. -/
noncomputable def threeModCPT (v : Fin 5)
    (pa : ∀ _ : threeModDigraph.inNeighborSet v, Bool) (val : Bool) : ℝ :=
  if v = 0 then (if val then 3 / 4 else 1 / 4)
  else if h4 : v = 4 then
    if pa ⟨0, h4 ▸ Digraph.mem_inNeighborSet_iff.mpr threeMod_adj_0_4⟩
    then (if pa ⟨1, h4 ▸ Digraph.mem_inNeighborSet_iff.mpr threeMod_adj_1_4⟩ = val
      then 3 / 4 else 1 / 4)
    else (if pa ⟨1, h4 ▸ Digraph.mem_inNeighborSet_iff.mpr threeMod_adj_1_4⟩ = val
      then 1 / 5 else 4 / 5)
  else 1 / 2

/-- `threeModCPT` is a valid conditional probability table family on `threeModDigraph`. -/
theorem isCondProbTableFamily_threeModCPT :
    ProbabilityTheory.IsCondProbTableFamily (α := fun _ ↦ Bool) threeModDigraph threeModCPT := by
  rw [ProbabilityTheory.isCondProbTableFamily_iff]
  intro v pa
  have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by fin_cases v <;> simp
  refine ⟨fun b ↦ ?_, ?_⟩
  · rcases hv with rfl | rfl | rfl | rfl | rfl <;> dsimp only [threeModCPT] <;> split_ifs <;>
      norm_num
  · rw [Fintype.sum_bool]
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> dsimp only [threeModCPT]
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · simp only [show (4 : Fin 5) ≠ 0 by decide, ↓reduceIte, ↓reduceDIte]
      by_cases h0 : pa ⟨0, Digraph.mem_inNeighborSet_iff.mpr threeMod_adj_0_4⟩ = true <;>
        by_cases h1 : pa ⟨1, Digraph.mem_inNeighborSet_iff.mpr threeMod_adj_1_4⟩ = true <;>
        simp [h0, h1] <;> norm_num

private lemma threeMod_B0_condDensity_eq (x θMain : Fin 5 → Bool)
    (tilde : threeModPartition.parts → Fin 5 → Bool) :
    moduleCondDensity threeModDigraph (fun _ ↦ MeasureTheory.Measure.count) threeModCPT
        threeModDataNodes threeModPartition threeModOrdering threeModDecisionSet threeModB0 x θMain
        tilde =
      if θMain 0 then 3 / 4 else 1 / 4 := by
  have hsets := threeMod_sets
  rw [moduleCondDensity_count_eq]
  have hne : (moduleUpdateSet threeModDigraph threeModDataNodes threeModPartition threeModOrdering
      threeModDecisionSet threeModB0).Nonempty := by
    rw [hsets.1]; exact Finset.singleton_nonempty _
  have hfree : moduleUpdateSet threeModDigraph threeModDataNodes threeModPartition threeModOrdering
      threeModDecisionSet threeModB0 ∪ moduleTildeSet threeModDigraph threeModDataNodes
      threeModPartition threeModOrdering threeModDecisionSet threeModB0 = {0} := by
    rw [hsets.1, hsets.2.1, Finset.union_empty]
  simp only [hne, ↓reduceIte]
  have hw_eq : ∀ (θAlt : Fin 5 → Bool) (tAlt : threeModPartition.parts → Fin 5 → Bool),
      moduleJointWeight threeModDigraph threeModCPT threeModDataNodes threeModPartition
          threeModOrdering threeModDecisionSet threeModB0 x θAlt tAlt =
        (if θAlt 0 then 3 / 4 else 1 / 4) * (1 / 2 : ℝ) := by
    intro θAlt tAlt
    rw [moduleJointWeight_def, moduleActiveVars_threeModB0,
      Finset.prod_pair (by decide : (0 : Fin 5) ≠ 2)]
    have hc0 : moduleConfig threeModDigraph threeModDataNodes threeModPartition threeModOrdering
        threeModDecisionSet threeModB0 x θAlt tAlt 0 = θAlt 0 := by
      rw [moduleConfig_def]
      simp [threeMod_zero_notMem_data, hsets.1]
    have hc2 : moduleConfig threeModDigraph threeModDataNodes threeModPartition threeModOrdering
        threeModDecisionSet threeModB0 x θAlt tAlt 2 = x 2 := by
      rw [moduleConfig_def]
      simp [show (2 : Fin 5) ∈ threeModDataNodes by decide]
    rw [hc0, hc2]
    dsimp only [threeModCPT]
    simp only [↓reduceIte, show (2 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 4 by decide,
      ↓reduceDIte]
  rw [hw_eq]
  let e := piSingletonEquiv (α := fun _ : Fin 5 ↦ Bool)
    (moduleUpdateSet threeModDigraph threeModDataNodes threeModPartition threeModOrdering
      threeModDecisionSet threeModB0 ∪ moduleTildeSet threeModDigraph threeModDataNodes
      threeModPartition threeModOrdering threeModDecisionSet threeModB0) 0 hfree
  have hden : (∑ u : (↥(moduleUpdateSet threeModDigraph threeModDataNodes threeModPartition
      threeModOrdering threeModDecisionSet threeModB0 ∪ moduleTildeSet threeModDigraph
      threeModDataNodes threeModPartition threeModOrdering threeModDecisionSet threeModB0) → Bool),
      moduleJointWeight threeModDigraph threeModCPT threeModDataNodes threeModPartition
        threeModOrdering threeModDecisionSet threeModB0 x
        (fun v ↦ if h : v ∈ moduleUpdateSet threeModDigraph threeModDataNodes threeModPartition
            threeModOrdering threeModDecisionSet threeModB0 ∪ moduleTildeSet threeModDigraph
            threeModDataNodes threeModPartition threeModOrdering threeModDecisionSet threeModB0
            then u ⟨v, h⟩ else θMain v)
        (fun B₀ v ↦ if h : B₀ = threeModB0 ∧ v ∈ moduleUpdateSet threeModDigraph threeModDataNodes
            threeModPartition threeModOrdering threeModDecisionSet threeModB0 ∪ moduleTildeSet
            threeModDigraph threeModDataNodes threeModPartition threeModOrdering threeModDecisionSet
            threeModB0 then u ⟨v, h.2⟩ else tilde B₀ v)) = (1 / 2 : ℝ) := by
    rw [(Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm]
    have h0mem : (0 : Fin 5) ∈ moduleUpdateSet threeModDigraph threeModDataNodes threeModPartition
        threeModOrdering threeModDecisionSet threeModB0 ∪ moduleTildeSet threeModDigraph
        threeModDataNodes threeModPartition threeModOrdering threeModDecisionSet threeModB0 := by
      rw [hfree]; exact Finset.mem_singleton_self 0
    have hval : ∀ b : Bool, e b ⟨0, h0mem⟩ = b :=
      fun b ↦ piSingletonEquiv_apply (α := fun _ : Fin 5 ↦ Bool) hfree b h0mem
    simp_rw [hw_eq]
    simp only [h0mem, ↓reduceDIte, hval, Fintype.sum_bool]
    norm_num
  rw [hden]
  cases θMain 0 <;> norm_num

private lemma threeMod_B2_weight_eq (x θAlt : Fin 5 → Bool)
    (tAlt : threeModPartition.parts → Fin 5 → Bool) :
    moduleJointWeight threeModDigraph threeModCPT threeModDataNodes threeModPartition
        threeModOrdering threeModDecisionSet threeModB2 x θAlt tAlt =
      (if tAlt threeModB1 0 then (3 / 4 : ℝ) else 1 / 4) * (1 / 2) *
        (if tAlt threeModB1 0 then (if θAlt 1 = x 4 then 3 / 4 else 1 / 4)
         else (if θAlt 1 = x 4 then 1 / 5 else 4 / 5)) := by
  have hsets := threeMod_sets
  rw [moduleJointWeight_def, moduleActiveVars_threeModB2,
    Finset.prod_insert (by decide : (0 : Fin 5) ∉ ({1, 4} : Finset (Fin 5))),
    Finset.prod_pair (by decide : (1 : Fin 5) ≠ 4), ← mul_assoc]
  have hc0 : moduleConfig threeModDigraph threeModDataNodes threeModPartition threeModOrdering
      threeModDecisionSet threeModB2 x θAlt tAlt 0 = tAlt threeModB1 0 := by
    rw [moduleConfig_def]
    have h0U : (0 : Fin 5) ∉ moduleUpdateSet threeModDigraph threeModDataNodes threeModPartition
        threeModOrdering threeModDecisionSet threeModB2 := by rw [hsets.2.2.2.2.2.2.1]; decide
    have h0T : (0 : Fin 5) ∉ moduleTildeSet threeModDigraph threeModDataNodes threeModPartition
        threeModOrdering threeModDecisionSet threeModB2 := by
      rw [hsets.2.2.2.2.2.2.2.1]; exact Finset.notMem_empty _
    have h0C : (0 : Fin 5) ∈ moduleCondParams threeModDigraph threeModDataNodes threeModPartition
        threeModOrdering threeModDecisionSet threeModB2 := by
      rw [hsets.2.2.2.2.2.2.2.2]; exact Finset.mem_singleton_self _
    have hsrc : condSourceModule threeModDigraph threeModDataNodes threeModPartition
        threeModOrdering threeModDecisionSet threeModB2 h0C = threeModB1 :=
      threeMod_condSourceModule_B2_zero
    have h0notUB1 : (0 : Fin 5) ∉ moduleUpdateSet threeModDigraph threeModDataNodes
        threeModPartition threeModOrdering threeModDecisionSet threeModB1 := by
      rw [hsets.2.2.2.1]; exact Finset.notMem_empty _
    simp only [threeMod_zero_notMem_data, h0U, h0T, h0C, hsrc, h0notUB1, ↓reduceIte, ↓reduceDIte]
  have hc1 : moduleConfig threeModDigraph threeModDataNodes threeModPartition threeModOrdering
      threeModDecisionSet threeModB2 x θAlt tAlt 1 = θAlt 1 := by
    rw [moduleConfig_def]
    have h1U : (1 : Fin 5) ∈ moduleUpdateSet threeModDigraph threeModDataNodes threeModPartition
        threeModOrdering threeModDecisionSet threeModB2 := by
      rw [hsets.2.2.2.2.2.2.1]; exact Finset.mem_singleton_self _
    simp [threeMod_one_notMem_data, h1U]
  have hc4 : moduleConfig threeModDigraph threeModDataNodes threeModPartition threeModOrdering
      threeModDecisionSet threeModB2 x θAlt tAlt 4 = x 4 := by
    rw [moduleConfig_def]; simp [show (4 : Fin 5) ∈ threeModDataNodes by decide]
  have hK0 : threeModCPT 0 (fun w ↦ moduleConfig threeModDigraph threeModDataNodes threeModPartition
      threeModOrdering threeModDecisionSet threeModB2 x θAlt tAlt w.1)
      (moduleConfig threeModDigraph threeModDataNodes threeModPartition threeModOrdering
        threeModDecisionSet threeModB2 x θAlt tAlt 0) =
      if tAlt threeModB1 0 then 3 / 4 else 1 / 4 := by
    rw [hc0]; dsimp only [threeModCPT]; simp
  have hK1 : threeModCPT 1 (fun w ↦ moduleConfig threeModDigraph threeModDataNodes threeModPartition
      threeModOrdering threeModDecisionSet threeModB2 x θAlt tAlt w.1)
      (moduleConfig threeModDigraph threeModDataNodes threeModPartition threeModOrdering
        threeModDecisionSet threeModB2 x θAlt tAlt 1) = 1 / 2 := by
    dsimp only [threeModCPT]; simp
  have hK4 : threeModCPT 4 (fun w ↦ moduleConfig threeModDigraph threeModDataNodes threeModPartition
      threeModOrdering threeModDecisionSet threeModB2 x θAlt tAlt w.1)
      (moduleConfig threeModDigraph threeModDataNodes threeModPartition threeModOrdering
        threeModDecisionSet threeModB2 x θAlt tAlt 4) =
      if tAlt threeModB1 0 then (if θAlt 1 = x 4 then 3 / 4 else 1 / 4)
      else (if θAlt 1 = x 4 then 1 / 5 else 4 / 5) := by
    dsimp only [threeModCPT]
    simp only [show (4 : Fin 5) ≠ 0 by decide, ↓reduceIte, ↓reduceDIte, hc0, hc1, hc4]
  rw [hK0, hK1, hK4]

private lemma threeMod_B2_condDensity_eq (x θMain : Fin 5 → Bool)
    (tilde : threeModPartition.parts → Fin 5 → Bool) :
    moduleCondDensity threeModDigraph (fun _ ↦ MeasureTheory.Measure.count) threeModCPT
        threeModDataNodes threeModPartition threeModOrdering threeModDecisionSet threeModB2 x θMain
        tilde =
      if tilde threeModB1 0 then (if θMain 1 = x 4 then 3 / 4 else 1 / 4)
      else (if θMain 1 = x 4 then 1 / 5 else 4 / 5) := by
  have hsets := threeMod_sets
  rw [moduleCondDensity_count_eq]
  have hne : (moduleUpdateSet threeModDigraph threeModDataNodes threeModPartition threeModOrdering
      threeModDecisionSet threeModB2).Nonempty := by
    rw [hsets.2.2.2.2.2.2.1]; exact Finset.singleton_nonempty _
  have hfree : moduleUpdateSet threeModDigraph threeModDataNodes threeModPartition threeModOrdering
      threeModDecisionSet threeModB2 ∪ moduleTildeSet threeModDigraph threeModDataNodes
      threeModPartition threeModOrdering threeModDecisionSet threeModB2 = {1} := by
    rw [hsets.2.2.2.2.2.2.1, hsets.2.2.2.2.2.2.2.1, Finset.union_empty]
  simp only [hne, ↓reduceIte]
  rw [threeMod_B2_weight_eq]
  let e := piSingletonEquiv (α := fun _ : Fin 5 ↦ Bool)
    (moduleUpdateSet threeModDigraph threeModDataNodes threeModPartition threeModOrdering
      threeModDecisionSet threeModB2 ∪ moduleTildeSet threeModDigraph threeModDataNodes
      threeModPartition threeModOrdering threeModDecisionSet threeModB2) 1 hfree
  have hden : (∑ u : (↥(moduleUpdateSet threeModDigraph threeModDataNodes threeModPartition
      threeModOrdering threeModDecisionSet threeModB2 ∪ moduleTildeSet threeModDigraph
      threeModDataNodes threeModPartition threeModOrdering threeModDecisionSet threeModB2) → Bool),
      moduleJointWeight threeModDigraph threeModCPT threeModDataNodes threeModPartition
        threeModOrdering threeModDecisionSet threeModB2 x
        (fun v ↦ if h : v ∈ moduleUpdateSet threeModDigraph threeModDataNodes threeModPartition
            threeModOrdering threeModDecisionSet threeModB2 ∪ moduleTildeSet threeModDigraph
            threeModDataNodes threeModPartition threeModOrdering threeModDecisionSet threeModB2
            then u ⟨v, h⟩ else θMain v)
        (fun B₀ v ↦ if h : B₀ = threeModB2 ∧ v ∈ moduleUpdateSet threeModDigraph threeModDataNodes
            threeModPartition threeModOrdering threeModDecisionSet threeModB2 ∪ moduleTildeSet
            threeModDigraph threeModDataNodes threeModPartition threeModOrdering threeModDecisionSet
            threeModB2 then u ⟨v, h.2⟩ else tilde B₀ v)) =
      (if tilde threeModB1 0 then (3 / 4 : ℝ) else 1 / 4) * (1 / 2) := by
    rw [(Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm]
    have h1mem : (1 : Fin 5) ∈ moduleUpdateSet threeModDigraph threeModDataNodes threeModPartition
        threeModOrdering threeModDecisionSet threeModB2 ∪ moduleTildeSet threeModDigraph
        threeModDataNodes threeModPartition threeModOrdering threeModDecisionSet threeModB2 := by
      rw [hfree]; exact Finset.mem_singleton_self 1
    have hval : ∀ b : Bool, e b ⟨1, h1mem⟩ = b :=
      fun b ↦ piSingletonEquiv_apply (α := fun _ : Fin 5 ↦ Bool) hfree b h1mem
    have hb1ne : threeModB1 ≠ threeModB2 := threeModB1_ne_B2
    simp_rw [threeMod_B2_weight_eq]
    simp only [h1mem, ↓reduceDIte, hval, hb1ne, false_and, Fintype.sum_bool]
    cases tilde threeModB1 0 <;> cases x 4 <;> norm_num
  rw [hden]
  cases tilde threeModB1 0 <;> cases θMain 1 <;> cases x 4 <;> norm_num

/-- **3-module tilde-conditioning regression (`moduleCondDensity`)**: when module `threeModB2`
conditions on `threeModB1`'s tilde copy (`tilde threeModB1 0 = true`) while main `θMain 0 = false`
differs, `moduleCondDensity` evaluates strictly to the `tilde threeModB1 0` branch (`3/4` at
`x 4 = true, θMain 1 = true`) and sums over `ϕ` to `1`. -/
theorem threeMod_condDensity_B2_sum_eq_one (x : Fin 5 → Bool) :
    moduleCondDensity threeModDigraph (fun _ ↦ MeasureTheory.Measure.count) threeModCPT
        threeModDataNodes threeModPartition threeModOrdering threeModDecisionSet threeModB2
        (fun _ ↦ true) (fun _ ↦ false) (fun _ _ ↦ true) = 1 / 4 ∧
      moduleCondDensity threeModDigraph (fun _ ↦ MeasureTheory.Measure.count) threeModCPT
        threeModDataNodes threeModPartition threeModOrdering threeModDecisionSet threeModB2
        (fun _ ↦ true) (fun v ↦ if v = 1 then true else false) (fun _ _ ↦ true) = 3 / 4 ∧
      (∑ ph : Bool,
        moduleCondDensity threeModDigraph (fun _ ↦ MeasureTheory.Measure.count) threeModCPT
          threeModDataNodes threeModPartition threeModOrdering threeModDecisionSet threeModB2 x
          (fun v ↦ if v = 1 then ph else false) (fun _ _ ↦ true)) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [threeMod_B2_condDensity_eq]; norm_num
  · rw [threeMod_B2_condDensity_eq]; norm_num
  · simp_rw [threeMod_B2_condDensity_eq, Fintype.sum_bool]
    cases x 4 <;> norm_num

/-- **3-module tilde-cut posterior normalization regression**: for any data `x` and normalized prior
`tildePrior`, `tildeCutPosteriorDensity` on `threeModPartition` integrates/sums to `1` over `(θ, ϕ)`
even when module `threeModB2` conditions on module `threeModB1`'s tilde copy. -/
theorem threeMod_tildeCutPosterior_sum_eq_one (x : Fin 5 → Bool)
    (tildePrior : Fin 5 → Bool → ℝ) (hprior : tildePrior 0 true + tildePrior 0 false = 1) :
    (∑ θ₀ : Bool, ∑ θ₁ : Bool,
      tildeCutPosteriorDensity threeModDigraph (fun _ ↦ MeasureTheory.Measure.count) threeModCPT
        threeModDataNodes threeModPartition threeModOrdering threeModDecisionSet tildePrior x
        (fun v ↦ if v = 0 then θ₀ else θ₁)) = 1 := by
  classical
  have hsets := threeMod_sets
  have heval : ∀ θ₀ θ₁ : Bool,
      tildeCutPosteriorDensity threeModDigraph (fun _ ↦ MeasureTheory.Measure.count) threeModCPT
          threeModDataNodes threeModPartition threeModOrdering threeModDecisionSet tildePrior x
          (fun v ↦ if v = 0 then θ₀ else θ₁) =
        (if θ₀ then (3 / 4 : ℝ) else 1 / 4) *
          (tildePrior 0 true * (if θ₁ = x 4 then (3 / 4 : ℝ) else 1 / 4) +
            tildePrior 0 false * (if θ₁ = x 4 then (1 / 5 : ℝ) else 4 / 5)) := by
    intro θ₀ θ₁
    rw [tildeCutPosteriorDensity_count_eq,
      isolatedParamDensity_eq_one_of_eq_empty _ _ _ _ _ _ threeMod_isolatedParams_empty, one_mul]
    let eAll := piSingletonEquiv (α := fun p : threeModPartition.parts × Fin 5 ↦ Bool)
      (allTildePairs threeModDigraph threeModDataNodes threeModPartition threeModOrdering
        threeModDecisionSet) (threeModB1, 0) threeMod_allTildePairs
    rw [(Fintype.sum_equiv eAll _ _ fun _ ↦ rfl).symm]
    let partsSet : Finset threeModPartition.parts := {threeModB0, threeModB1, threeModB2}
    have hparts_univ : (Finset.univ : Finset threeModPartition.parts) = partsSet := by
      ext B
      simp only [partsSet, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact threeModPart_cases B
    have hp0 : (threeModB1, (0 : Fin 5)) ∈ allTildePairs threeModDigraph threeModDataNodes
        threeModPartition threeModOrdering threeModDecisionSet := by
      rw [threeMod_allTildePairs]; exact Finset.mem_singleton_self _
    have hterm : ∀ t : Bool,
        (∏ B : threeModPartition.parts,
          moduleCondDensity threeModDigraph (fun _ ↦ MeasureTheory.Measure.count) threeModCPT
            threeModDataNodes threeModPartition threeModOrdering threeModDecisionSet B x
            (fun v ↦ if v = 0 then θ₀ else θ₁)
            (fun B v ↦ if h : (B, v) ∈ allTildePairs threeModDigraph threeModDataNodes
              threeModPartition threeModOrdering threeModDecisionSet then eAll t ⟨(B, v), h⟩
              else if v = 0 then θ₀ else θ₁)) *
          (∏ p : allTildePairs threeModDigraph threeModDataNodes threeModPartition threeModOrdering
            threeModDecisionSet, tildePrior p.1.2 (eAll t p)) =
        (if θ₀ then (3 / 4 : ℝ) else 1 / 4) *
          (tildePrior 0 t *
            (if t then (if θ₁ = x 4 then (3 / 4 : ℝ) else 1 / 4)
             else (if θ₁ = x 4 then (1 / 5 : ℝ) else 4 / 5))) := by
      intro t
      have hprod_t :
          (∏ p : allTildePairs threeModDigraph threeModDataNodes threeModPartition threeModOrdering
            threeModDecisionSet, tildePrior p.1.2 (eAll t p)) = tildePrior 0 t := by
        let p₀ : allTildePairs threeModDigraph threeModDataNodes threeModPartition threeModOrdering
            threeModDecisionSet := ⟨(threeModB1, 0), hp0⟩
        have huniq : ∀ p : allTildePairs threeModDigraph threeModDataNodes threeModPartition
            threeModOrdering threeModDecisionSet, p = p₀ := fun p ↦ Subtype.ext
          (Finset.mem_singleton.mp ((Finset.ext_iff.mp threeMod_allTildePairs p.1).mp p.2))
        rw [Fintype.prod_eq_single p₀ (fun p hp ↦ absurd (huniq p) hp)]
        have heval_p : eAll t p₀ = t := by
          dsimp only [eAll, p₀]
          exact piSingletonEquiv_apply (α := fun p : threeModPartition.parts × Fin 5 ↦ Bool)
            threeMod_allTildePairs t hp0
        rw [heval_p]
      rw [hprod_t]
      change (Finset.univ : Finset threeModPartition.parts).prod _ * tildePrior 0 t = _
      rw [hparts_univ, Finset.prod_insert (by simp [threeModB0_ne_B1, threeModB0_ne_B2]),
        Finset.prod_pair threeModB1_ne_B2]
      have hB1_empty : ¬ (moduleUpdateSet threeModDigraph threeModDataNodes threeModPartition
          threeModOrdering threeModDecisionSet threeModB1).Nonempty := by
        rw [hsets.2.2.2.1]; simp
      have hB1_one : moduleCondDensity threeModDigraph (fun _ ↦ MeasureTheory.Measure.count)
          threeModCPT threeModDataNodes threeModPartition threeModOrdering threeModDecisionSet
          threeModB1 x (fun v ↦ if v = 0 then θ₀ else θ₁)
          (fun B v ↦ if h : (B, v) ∈ allTildePairs threeModDigraph threeModDataNodes
            threeModPartition threeModOrdering threeModDecisionSet then eAll t ⟨(B, v), h⟩
            else if v = 0 then θ₀ else θ₁) = 1 := by
        rw [moduleCondDensity_count_eq, ite_eq_right (by simpa using hB1_empty)]
      rw [threeMod_B0_condDensity_eq, hB1_one, one_mul, threeMod_B2_condDensity_eq]
      have heval_b1 : eAll t ⟨(threeModB1, 0), hp0⟩ = t := by
        dsimp only [eAll]
        exact piSingletonEquiv_apply (α := fun p : threeModPartition.parts × Fin 5 ↦ Bool)
          threeMod_allTildePairs t hp0
      simp only [hp0, ↓reduceDIte, heval_b1, ↓reduceIte, show (1 : Fin 5) ≠ 0 by decide]
      ring
    simp_rw [hterm, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  simp_rw [heval, Fintype.sum_bool]
  cases hx4 : x 4 <;>
    · simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
      calc
        _ = (tildePrior 0 true + tildePrior 0 false) := by ring
        _ = 1 := hprior

end ThreeModuleTildeRegression

end Papers.arxiv_2311_05248
