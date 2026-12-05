module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Sellier, "Parameterized
   Matroid-Constrained Maximum Coverage", arXiv:2308.06520, https://arxiv.org/abs/2308.06520.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Matroid.Greedy
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Papers.arxiv_2308_06520.Defs
public import Papers.arxiv_2308_06520.DensityBalanced

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Combinatorics.Matroid.Closure
import Mathlib.Combinatorics.Matroid.Loop
import Mathlib.Combinatorics.Matroid.Minor.Restrict
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Linarith

/-!
# Kernel Construction Algorithms and Matroid Union Equivalence

This module formalizes the algorithmic kernel constructions in Section 3 (`sec:kernel`) of
François Sellier's *Parameterized Matroid-Constrained Maximum Coverage* (`arXiv:2308.06520`):

- `KernelState`, `kernelStep`, `kernelRun`, `algo1Kernel`: Algorithm 1
  (`algo:kernel-construction`, `main.tex:371-390`) together with its block decomposition
  `V' = X_1 ∪ ... ∪ X_r ∪ R` (`eq:kernel-decomp`, `main.tex:407`),
- `KernelInv`, `kernelStep_trigger_density_eq`, `kernelRun_inv`: the loop invariant establishing
  Claim `claim:line-ineg-kernel` (`main.tex:392-403`) and tracking dismissed elements for the
  analysis of Lemma `lem:ratio-kernel`,
- `algo2Kernel`: Algorithm 2 (`algo:simple-kernel-construction`, `main.tex:534-546`), wired
  directly to `Cslib.Algorithms.Lean.Matroid.greedySelect` on `matroidUnionPow M ρ`,
- `algo1Kernel_eq_algo2Kernel` and `algo1Kernel_isMaxWeightIndep`: Proposition
  `prop:equiv-algo-kernel` (`main.tex:548-564`),
- `exists_sorted_list_greedySelect_eq_of_isBase`: Edmonds' tie-breaking greedy characterization of
  maximum-weight bases in a finite matroid (used in the proof of Theorem `thm:ratio-union`,
  `main.tex:569`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Function
open scoped ENNReal Matroid

namespace Papers.arxiv_2308_06520

section BlockPrefix

variable {α : Type*}

/-- Union of the first `j` blocks in a list `blocks : List (Finset α)`. -/
def blockPrefix [DecidableEq α] (blocks : List (Finset α)) (j : ℕ) : Finset α :=
  (blocks.take j).foldl (· ∪ ·) ∅

private lemma foldl_union_eq [DecidableEq α] (l : List (Finset α)) (acc : Finset α) :
    l.foldl (· ∪ ·) acc = acc ∪ l.foldl (· ∪ ·) ∅ := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Finset.empty_union]
    rw [ih (acc ∪ a), ih a, Finset.union_assoc]

private lemma mem_foldl_union_iff [DecidableEq α] (l : List (Finset α)) (x : α) :
    x ∈ l.foldl (· ∪ ·) ∅ ↔ ∃ X ∈ l, x ∈ X := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Finset.empty_union]
    rw [foldl_union_eq t a, Finset.mem_union, ih]
    simp

/-- Membership characterization of `blockPrefix`. -/
theorem mem_blockPrefix_iff [DecidableEq α] (blocks : List (Finset α)) (j : ℕ) (x : α) :
    x ∈ blockPrefix blocks j ↔ ∃ (i : ℕ) (_ : i < min j blocks.length), x ∈ blocks[i] := by
  rw [blockPrefix, mem_foldl_union_iff]
  constructor
  · rintro ⟨X, hX, hx⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hX
    rw [List.length_take] at hi
    rw [List.getElem_take] at hx
    exact ⟨i, hi, hx⟩
  · rintro ⟨i, hi, hx⟩
    have hi' : i < (blocks.take j).length := by rwa [List.length_take]
    refine ⟨(blocks.take j)[i], List.getElem_mem hi', ?_⟩
    rwa [List.getElem_take]

/-- `blockPrefix blocks 0` is empty. -/
@[simp]
theorem blockPrefix_zero [DecidableEq α] (blocks : List (Finset α)) :
    blockPrefix blocks 0 = ∅ := by
  simp [blockPrefix]

/-- `blockPrefix` is monotone in the prefix length. -/
theorem blockPrefix_mono [DecidableEq α] (blocks : List (Finset α)) {i j : ℕ} (hij : i ≤ j) :
    blockPrefix blocks i ⊆ blockPrefix blocks j := by
  intro x hx
  obtain ⟨k, hk, hxk⟩ := (mem_blockPrefix_iff blocks i x).mp hx
  exact (mem_blockPrefix_iff blocks j x).mpr ⟨k, by omega, hxk⟩

/-- Appending a block at the end does not alter prefixes of length `≤ blocks.length`. -/
theorem blockPrefix_append_of_le [DecidableEq α] (blocks : List (Finset α)) (X : Finset α)
    {j : ℕ} (hj : j ≤ blocks.length) :
    blockPrefix (blocks ++ [X]) j = blockPrefix blocks j := by
  simp [blockPrefix, List.take_append_of_le_length hj]

/-- Taking all `blocks.length + 1` blocks after appending `X` adds `X` to the union. -/
theorem blockPrefix_append_succ [DecidableEq α] (blocks : List (Finset α)) (X : Finset α) :
    blockPrefix (blocks ++ [X]) (blocks.length + 1) =
      blockPrefix blocks blocks.length ∪ X := by
  simp only [blockPrefix, List.take_length]
  rw [show (blocks ++ [X]).take (blocks.length + 1) = blocks ++ [X] by
    rw [List.take_of_length_le]; simp]
  simp

/-- A block `blocks[j]` is contained in `blockPrefix blocks (j + 1)`. -/
theorem getElem_subset_blockPrefix_succ [DecidableEq α] (blocks : List (Finset α))
    {j : ℕ} (hj : j < blocks.length) :
    blocks[j] ⊆ blockPrefix blocks (j + 1) := by
  intro x hx
  exact (mem_blockPrefix_iff blocks (j + 1) x).mpr ⟨j, by omega, hx⟩

/-- `blockPrefix blocks (j + 1)` splits as `blockPrefix blocks j ∪ blocks[j]`. -/
theorem blockPrefix_succ [DecidableEq α] (blocks : List (Finset α))
    {j : ℕ} (hj : j < blocks.length) :
    blockPrefix blocks (j + 1) = blockPrefix blocks j ∪ blocks[j] := by
  ext x
  simp only [mem_blockPrefix_iff, Finset.mem_union]
  constructor
  · rintro ⟨i, hi, hxi⟩
    by_cases hij : i = j
    · subst hij; exact Or.inr hxi
    · exact Or.inl ⟨i, by omega, hxi⟩
  · rintro (⟨i, hi, hxi⟩ | hxj)
    · exact ⟨i, by omega, hxi⟩
    · exact ⟨j, by omega, hxj⟩

end BlockPrefix

section Algorithm1

variable {α : Type*}

/-- State of Algorithm 1 (`algo:kernel-construction`, `main.tex:371-390`): the list of extracted
`ρ`-DBS blocks `blocks = [X_1, ..., X_j]` and the current auxiliary candidate set `cand = C`. -/
@[ext]
structure KernelState (α : Type*) where
  /-- Extracted `ρ`-DBS blocks in chronological order. -/
  blocks : List (Finset α)
  /-- Auxiliary candidate set `C` not yet committed into a `ρ`-DBS block. -/
  cand : Finset α

/-- The committed kernel `V' = X_1 ∪ ... ∪ X_j` of a `KernelState`. -/
def KernelState.kernel [DecidableEq α] (st : KernelState α) : Finset α :=
  blockPrefix st.blocks st.blocks.length

/-- Formula expressing `st.kernel` as the full prefix union of `st.blocks`. -/
theorem KernelState.kernel_eq_blockPrefix [DecidableEq α] (st : KernelState α) :
    st.kernel = blockPrefix st.blocks st.blocks.length := by
  rfl

/-- The combined set `V' ∪ C` (equal to the final returned kernel at termination, Line 387). -/
def KernelState.total [DecidableEq α] (st : KernelState α) : Finset α :=
  st.kernel ∪ st.cand

/-- Formula expressing `st.total` as `st.kernel ∪ st.cand`. -/
theorem KernelState.total_eq_union [DecidableEq α] (st : KernelState α) :
    st.total = st.kernel ∪ st.cand := by
  rfl

/-- Initial empty state of Algorithm 1 (Line 375). -/
def KernelState.empty : KernelState α :=
  ⟨[], ∅⟩

@[simp]
theorem KernelState.kernel_empty [DecidableEq α] :
    (KernelState.empty : KernelState α).kernel = ∅ := by
  simp [KernelState.kernel, KernelState.empty, blockPrefix]

@[simp]
theorem KernelState.total_empty [DecidableEq α] :
    (KernelState.empty : KernelState α).total = ∅ := by
  simp [KernelState.total, KernelState.empty, KernelState.kernel, blockPrefix]

/-- One iteration of the loop in Algorithm 1 (`algo:kernel-construction`, `main.tex:376-386`). -/
noncomputable def kernelStep [DecidableEq α] (M : Matroid α) (ρ : ℕ)
    (st : KernelState α) (v : α) : KernelState α := by
  classical
  exact
    if v ∈ M.closure (st.kernel : Set α) then
      st
    else
      let C₁ : Finset α := insert v st.cand
      let X : Finset α := largestDensestSubset (M ／ (st.kernel : Set α)) C₁
      if (ρ : ℝ≥0∞) ≤ density (M ／ (st.kernel : Set α)) (X : Set α) then
        ⟨st.blocks ++ [X], C₁ \ X⟩
      else
        ⟨st.blocks, C₁⟩

/-- Execution of Algorithm 1 over a vertex list `vs`, returning the final `KernelState` with
blocks `X_1, ..., X_r` and remainder `R = cand` (`eq:kernel-decomp`, `main.tex:407`). -/
noncomputable def kernelRun [DecidableEq α] (M : Matroid α) (ρ : ℕ) (vs : List α) :
    KernelState α :=
  vs.foldl (kernelStep M ρ) KernelState.empty

/-- The approximate kernel `V' = X_1 ∪ ... ∪ X_r ∪ R` returned by Algorithm 1
(`algo:kernel-construction`, Line 387-388). -/
noncomputable def algo1Kernel [DecidableEq α] (M : Matroid α) (ρ : ℕ) (vs : List α) :
    Finset α :=
  (kernelRun M ρ vs).total

/-- Formula expressing `algo1Kernel M ρ vs` as `(kernelRun M ρ vs).total`. -/
theorem algo1Kernel_eq_total [DecidableEq α] (M : Matroid α) (ρ : ℕ) (vs : List α) :
    algo1Kernel M ρ vs = (kernelRun M ρ vs).total := by
  rfl

/-- When `v` is spanned by `st.kernel`, `kernelStep` leaves the state unchanged. -/
theorem kernelStep_of_mem_closure [DecidableEq α] (M : Matroid α) (ρ : ℕ)
    (st : KernelState α) {v : α} (hcl : v ∈ M.closure (st.kernel : Set α)) :
    kernelStep M ρ st v = st := by
  classical
  simp [kernelStep, hcl]

/-- When `v` is not spanned by `st.kernel`, `kernelStep` inserts `v` into `total`. -/
theorem kernelStep_total_of_notMem_closure [DecidableEq α] (M : Matroid α) (ρ : ℕ)
    (st : KernelState α) {v : α} (hcl : v ∉ M.closure (st.kernel : Set α)) :
    (kernelStep M ρ st v).total = insert v st.total := by
  classical
  dsimp only [kernelStep]
  rw [ite_eq_right hcl]
  split_ifs with hge
  · simp only [KernelState.total, KernelState.kernel, List.length_append, List.length_singleton,
      blockPrefix_append_succ]
    have hXsub : largestDensestSubset (M ／ (st.kernel : Set α)) (insert v st.cand) ⊆
        insert v st.cand :=
      largestDensestSubset_subset _ _
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ((hxk | hxX) | ⟨hxv | hxc, _⟩)
      · exact Or.inr (Or.inl hxk)
      · rcases Finset.mem_insert.mp (hXsub hxX) with rfl | hxc
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hxc)
      · exact Or.inl hxv
      · exact Or.inr (Or.inr hxc)
    · rintro (rfl | (hxk | hxc))
      · by_cases hxX : x ∈ largestDensestSubset (M ／ (st.kernel : Set α)) (insert x st.cand)
        · exact Or.inl (Or.inr hxX)
        · exact Or.inr ⟨Or.inl rfl, hxX⟩
      · exact Or.inl (Or.inl hxk)
      · by_cases hxX : x ∈ largestDensestSubset (M ／ (st.kernel : Set α)) (insert v st.cand)
        · exact Or.inl (Or.inr hxX)
        · exact Or.inr ⟨Or.inr hxc, hxX⟩
  · simp only [KernelState.total, KernelState.kernel]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto

/-- **Claim (`claim:line-ineg-kernel`, second part, `main.tex:393-394`)**: when Line 382 of
Algorithm 1 triggers (`ρ ≤ density (M / V') X`), the density of `X` in `M / V'` is *exactly* `ρ`
and `X` is a `ρ`-DBS in `M / V'`. -/
theorem kernelStep_trigger_density_eq [DecidableEq α] (M : Matroid α) [M.Finite]
    {ρ : ℕ} (hρ : 0 < ρ) {V' C : Finset α}
    (hCE : (C : Set α) ⊆ (M ／ (V' : Set α)).E)
    (hlt : ∀ U ⊆ (C : Set α), density (M ／ (V' : Set α)) U < (ρ : ℝ≥0∞))
    {v : α} (hvE : v ∈ M.E) (hvcl : v ∉ M.closure (V' : Set α))
    (hge : (ρ : ℝ≥0∞) ≤ density (M ／ (V' : Set α))
      (largestDensestSubset (M ／ (V' : Set α)) (insert v C) : Set α)) :
    let X := largestDensestSubset (M ／ (V' : Set α)) (insert v C)
    density (M ／ (V' : Set α)) (X : Set α) = (ρ : ℝ≥0∞) ∧
      IsDBS (M ／ (V' : Set α)) ρ (X : Set α) := by
  have : (M ／ (V' : Set α)).Finite :=
    ⟨M.ground_finite.subset (M.contract_ground_subset_ground _)⟩
  have hvnloop : (M ／ (V' : Set α)).IsNonloop v :=
    (Matroid.contract_isNonloop_iff).mpr ⟨hvE, hvcl⟩
  have hall_le : ∀ U ⊆ insert v (C : Set α), density (M ／ (V' : Set α)) U ≤ (ρ : ℝ≥0∞) :=
    density_insert_le_of_lt (M ／ (V' : Set α)) hρ hCE hlt hvnloop
  have hC₁E : ((insert v C : Finset α) : Set α) ⊆ (M ／ (V' : Set α)).E := by
    rw [Finset.coe_insert]
    exact Set.insert_subset hvnloop.mem_ground hCE
  set X : Finset α := largestDensestSubset (M ／ (V' : Set α)) (insert v C)
  have hXsub : (X : Set α) ⊆ insert v (C : Set α) := by
    rw [← Finset.coe_insert]
    exact Finset.coe_subset.mpr (largestDensestSubset_subset _ _)
  have hXeq : density (M ／ (V' : Set α)) (X : Set α) = (ρ : ℝ≥0∞) :=
    le_antisymm (hall_le (X : Set α) hXsub) hge
  refine ⟨hXeq, isDBS_iff.mpr ⟨hXsub.trans (by simpa using hC₁E), hXeq, fun U hU ↦
    hall_le U (hU.trans hXsub)⟩⟩

/-- Complete loop invariant for Algorithm 1 after processing a prefix `ps` of vertices sorted by
non-increasing weight `w`. -/
structure KernelInv [DecidableEq α] (M : Matroid α) (ρ : ℕ) (w : α → ℝ)
    (ps : List α) (st : KernelState α) : Prop where
  /-- Every extracted block is contained in `ps`. -/
  blocks_sub : ∀ X ∈ st.blocks, ∀ x ∈ X, x ∈ ps
  /-- The auxiliary set `C` is contained in `ps`. -/
  cand_sub : ∀ x ∈ st.cand, x ∈ ps
  /-- Extracted blocks are pairwise disjoint. -/
  disj_blocks : st.blocks.Pairwise Disjoint
  /-- The committed kernel `V'` and auxiliary set `C` are disjoint. -/
  disj_cand : Disjoint st.kernel st.cand
  /-- Each block `X_j` is a `ρ`-DBS in `M / (X_0 ∪ ... ∪ X_{j-1})`. -/
  blocks_dbs : ∀ (j : ℕ) (hj : j < st.blocks.length),
    IsDBS (M ／ (blockPrefix st.blocks j : Set α)) ρ (st.blocks[j] : Set α)
  /-- **Claim `claim:line-ineg-kernel`**: every subset `U ⊆ C` has density `< ρ` in `M / V'`. -/
  cand_lt : ∀ U ⊆ (st.cand : Set α), density (M ／ (st.kernel : Set α)) U < (ρ : ℝ≥0∞)
  /-- Every dismissed element `v ∈ ps \ (V' ∪ C)` is spanned by some prefix `X_0 ∪ ... ∪ X_{m-1}`
  whose elements all have weight `≥ w v`. -/
  dismissed : ∀ v ∈ ps, v ∉ st.total →
    ∃ m ≤ st.blocks.length, v ∈ M.closure (blockPrefix st.blocks m : Set α) ∧
      ∀ u ∈ blockPrefix st.blocks m, w v ≤ w u

/-- The initial empty state satisfies `KernelInv` on the empty prefix. -/
theorem kernelInv_empty [DecidableEq α] (M : Matroid α) {ρ : ℕ} (hρ : 0 < ρ) (w : α → ℝ) :
    KernelInv M ρ w [] KernelState.empty where
  blocks_sub _ h := by simp [KernelState.empty] at h
  cand_sub _ h := by simp [KernelState.empty] at h
  disj_blocks := by simp [KernelState.empty]
  disj_cand := by simp [KernelState.empty]
  blocks_dbs j hj := by simp [KernelState.empty] at hj
  cand_lt U hU := by
    have hU0 : U = ∅ := Set.subset_empty_iff.mp (by simpa [KernelState.empty] using hU)
    rw [hU0, density_empty]
    exact Nat.cast_pos.mpr hρ
  dismissed _ h := by simp at h

/-- `KernelInv` is preserved by each iteration `kernelStep` of Algorithm 1. -/
theorem kernelInv_step [DecidableEq α] (M : Matroid α) [M.Finite]
    {ρ : ℕ} (hρ : 0 < ρ) {w : α → ℝ} {ps : List α} {v : α} {st : KernelState α}
    (hinv : KernelInv M ρ w ps st)
    (hpsE : ∀ x ∈ ps, x ∈ M.E) (hvE : v ∈ M.E)
    (hvnot : v ∉ ps) (hw : ∀ u ∈ ps, w v ≤ w u) :
    KernelInv M ρ w (ps ++ [v]) (kernelStep M ρ st v) := by
  classical
  have : (M ／ (st.kernel : Set α)).Finite :=
    ⟨M.ground_finite.subset (M.contract_ground_subset_ground _)⟩
  have htot_sub : ∀ x ∈ st.total, x ∈ ps := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with hxk | hxc
    · obtain ⟨i, hi, hxi⟩ := (mem_blockPrefix_iff st.blocks st.blocks.length x).mp hxk
      exact hinv.blocks_sub _ (List.getElem_mem (by omega)) x hxi
    · exact hinv.cand_sub x hxc
  have hCE : (st.cand : Set α) ⊆ (M ／ (st.kernel : Set α)).E := by
    rw [Matroid.contract_ground]
    intro x hx
    exact ⟨hpsE x (hinv.cand_sub x hx),
      fun hxk ↦ Finset.disjoint_left.mp hinv.disj_cand hxk hx⟩
  dsimp only [kernelStep]
  split_ifs with hcl hge
  · refine ⟨fun X hX x hx ↦ List.mem_append_left _ (hinv.blocks_sub X hX x hx),
      fun x hx ↦ List.mem_append_left _ (hinv.cand_sub x hx),
      hinv.disj_blocks, hinv.disj_cand, hinv.blocks_dbs, hinv.cand_lt, ?_⟩
    intro x hx hxnot
    rcases List.mem_append.mp hx with hxps | hxv
    · exact hinv.dismissed x hxps hxnot
    · obtain rfl : x = v := List.mem_singleton.mp hxv
      refine ⟨st.blocks.length, le_rfl, hcl, fun u hu ↦ ?_⟩
      exact hw u (htot_sub u (Finset.mem_union_left _ hu))
  · set C₁ : Finset α := insert v st.cand
    set X : Finset α := largestDensestSubset (M ／ (st.kernel : Set α)) C₁
    have hXsubC₁ : X ⊆ C₁ := largestDensestSubset_subset _ _
    have htrig := kernelStep_trigger_density_eq M hρ hCE hinv.cand_lt hvE hcl hge
    have hXeq : density (M ／ (st.kernel : Set α)) (X : Set α) = (ρ : ℝ≥0∞) := htrig.1
    have hXDBS : IsDBS (M ／ (st.kernel : Set α)) ρ (X : Set α) := htrig.2
    have hvnot_kern : v ∉ st.kernel := fun hvk ↦ hvnot (htot_sub v (Finset.mem_union_left _ hvk))
    have hdisj_kC₁ : Disjoint st.kernel C₁ :=
      Finset.disjoint_insert_right.mpr ⟨hvnot_kern, hinv.disj_cand⟩
    have hdisj_kX : Disjoint st.kernel X := hdisj_kC₁.mono_right hXsubC₁
    have hC₁sub_ps : ∀ x ∈ C₁, x ∈ ps ++ [v] := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hxc
      · exact List.mem_append_right _ (List.mem_singleton_self _)
      · exact List.mem_append_left _ (hinv.cand_sub x hxc)
    have hC₁E : (C₁ : Set α) ⊆ (M ／ (st.kernel : Set α)).E := by
      rw [Matroid.contract_ground]
      intro x hx
      have hxE : x ∈ M.E := by
        rcases Finset.mem_insert.mp hx with rfl | hxc
        · exact hvE
        · exact hpsE x (hinv.cand_sub x hxc)
      exact ⟨hxE, fun hxk ↦ Finset.disjoint_left.mp hdisj_kC₁ hxk hx⟩
    have hkern' : (KernelState.mk (st.blocks ++ [X]) (C₁ \ X)).kernel = st.kernel ∪ X := by
      simp only [KernelState.kernel, List.length_append, List.length_singleton,
        blockPrefix_append_succ]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro Y hY x hx
      rcases List.mem_append.mp hY with hYb | hYX
      · exact List.mem_append_left _ (hinv.blocks_sub Y hYb x hx)
      · rw [List.mem_singleton.mp hYX] at hx
        exact hC₁sub_ps x (hXsubC₁ hx)
    · intro x hx
      exact hC₁sub_ps x (Finset.mem_sdiff.mp hx).1
    · rw [List.pairwise_append]
      refine ⟨hinv.disj_blocks, List.pairwise_singleton _ _, fun Y hY Z hZ ↦ ?_⟩
      rw [List.mem_singleton.mp hZ]
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hY
      have hsub : st.blocks[j] ⊆ st.kernel :=
        (getElem_subset_blockPrefix_succ st.blocks hj).trans
          (blockPrefix_mono st.blocks (by omega))
      exact hdisj_kX.mono_left hsub
    · rw [hkern']
      exact Finset.disjoint_union_left.mpr ⟨hdisj_kC₁.mono_right Finset.sdiff_subset,
        Finset.disjoint_sdiff⟩
    · intro j hj
      rw [List.length_append, List.length_singleton] at hj
      by_cases hlt : j < st.blocks.length
      · rw [blockPrefix_append_of_le st.blocks X (by omega),
          List.getElem_append_left hlt]
        exact hinv.blocks_dbs j hlt
      · have hjeq : j = st.blocks.length := by omega
        subst hjeq
        rw [blockPrefix_append_of_le st.blocks X le_rfl, List.getElem_append_right le_rfl]
        simpa [KernelState.kernel] using hXDBS
    · intro U hU
      rw [hkern', Finset.coe_union, ← Matroid.contract_contract]
      have hC₁ne : (C₁ : Set α).Nonempty := ⟨v, Finset.mem_insert_self v st.cand⟩
      have hmax : ∀ W ⊆ (C₁ : Set α),
          density (M ／ (st.kernel : Set α)) W ≤ density (M ／ (st.kernel : Set α)) (X : Set α) :=
        fun W hW ↦ by
          rw [density_largestDensestSubset (M ／ (st.kernel : Set α)) hC₁E]
          exact density_set_le_maxDensity _ hW
      have hlargest : ∀ W ⊆ (C₁ : Set α),
          density (M ／ (st.kernel : Set α)) W = density (M ／ (st.kernel : Set α)) (X : Set α) →
          W.ncard ≤ (X : Set α).ncard := fun W hW hWeq ↦ by
        rw [density_largestDensestSubset (M ／ (st.kernel : Set α)) hC₁E] at hWeq
        exact ncard_le_largestDensestSubset (M ／ (st.kernel : Set α)) hW hWeq
      have hU' : U ⊆ (C₁ : Set α) \ (X : Set α) := by
        simpa [Finset.coe_sdiff] using hU
      rw [← hXeq]
      exact density_contract_lt_of_largest_densest (M ／ (st.kernel : Set α)) hC₁E hC₁ne
        (Finset.coe_subset.mpr hXsubC₁) hmax hlargest hU'
    · intro x hx hxnot
      have htot' : (KernelState.mk (st.blocks ++ [X]) (C₁ \ X)).total = insert v st.total := by
        have h := kernelStep_total_of_notMem_closure M ρ st hcl
        dsimp only [kernelStep] at h
        rw [ite_eq_right hcl, ite_eq_left hge] at h
        exact h
      rw [htot', Finset.mem_insert, not_or] at hxnot
      rcases List.mem_append.mp hx with hxps | hxv
      · obtain ⟨m, hm, hmcl, hmw⟩ := hinv.dismissed x hxps hxnot.2
        refine ⟨m, by simp; omega, ?_, ?_⟩
        · rwa [blockPrefix_append_of_le st.blocks X hm]
        · simpa [blockPrefix_append_of_le st.blocks X hm] using hmw
      · exact absurd (List.mem_singleton.mp hxv) hxnot.1
  · set C₁ : Finset α := insert v st.cand
    have hvnloop : (M ／ (st.kernel : Set α)).IsNonloop v :=
      (Matroid.contract_isNonloop_iff).mpr ⟨hvE, hcl⟩
    have hvnot_kern : v ∉ st.kernel := fun hvk ↦ hvnot (htot_sub v (Finset.mem_union_left _ hvk))
    have hC₁E : (C₁ : Set α) ⊆ (M ／ (st.kernel : Set α)).E := by
      rw [Finset.coe_insert]
      exact Set.insert_subset hvnloop.mem_ground hCE
    have hXmax : density (M ／ (st.kernel : Set α))
        (largestDensestSubset (M ／ (st.kernel : Set α)) C₁ : Set α) =
        maxDensity (M ／ (st.kernel : Set α)) C₁ :=
      density_largestDensestSubset (M ／ (st.kernel : Set α)) hC₁E
    have hlt_C₁ : maxDensity (M ／ (st.kernel : Set α)) C₁ < (ρ : ℝ≥0∞) := by
      rw [← hXmax]
      exact lt_of_not_ge hge
    refine ⟨fun X hX x hx ↦ List.mem_append_left _ (hinv.blocks_sub X hX x hx), ?_,
      hinv.disj_blocks, Finset.disjoint_insert_right.mpr ⟨hvnot_kern, hinv.disj_cand⟩,
      hinv.blocks_dbs, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxc
      · exact List.mem_append_right _ (List.mem_singleton_self _)
      · exact List.mem_append_left _ (hinv.cand_sub x hxc)
    · intro U hU
      exact lt_of_le_of_lt (density_set_le_maxDensity _ hU) hlt_C₁
    · intro x hx hxnot
      have htot' : (KernelState.mk st.blocks C₁).total = insert v st.total := by
        ext z
        simp only [KernelState.total, KernelState.kernel, C₁, Finset.mem_union, Finset.mem_insert]
        tauto
      rw [htot', Finset.mem_insert, not_or] at hxnot
      rcases List.mem_append.mp hx with hxps | hxv
      · exact hinv.dismissed x hxps hxnot.2
      · exact absurd (List.mem_singleton.mp hxv) hxnot.1

/-- **Claim (`claim:line-ineg-kernel`, `main.tex:392-403`)**: for any duplicate-free list `vs` of
elements in `M.E` sorted in non-increasing order of weight `w`, the state `kernelRun M ρ vs`
satisfies the full invariant `KernelInv M ρ w vs (kernelRun M ρ vs)`. -/
theorem kernelRun_inv [DecidableEq α] (M : Matroid α) [M.Finite]
    {ρ : ℕ} (hρ : 0 < ρ) {w : α → ℝ} {vs : List α}
    (hvsE : ∀ x ∈ vs, x ∈ M.E) (hnodup : vs.Nodup)
    (hsorted : vs.Pairwise fun a b ↦ w b ≤ w a) :
    KernelInv M ρ w vs (kernelRun M ρ vs) := by
  induction vs using List.reverseRecOn with
  | nil => exact kernelInv_empty M hρ w
  | append_singleton ps v ih =>
    have hpsE : ∀ x ∈ ps, x ∈ M.E := fun x hx ↦ hvsE x (List.mem_append_left _ hx)
    have hvE : v ∈ M.E := hvsE v (List.mem_append_right _ (List.mem_singleton_self _))
    rw [List.nodup_append] at hnodup
    obtain ⟨hps_nd, _, hdisj⟩ := hnodup
    have hvnot : v ∉ ps := fun hvps ↦ hdisj v hvps v (List.mem_singleton_self v) rfl
    rw [List.pairwise_append] at hsorted
    obtain ⟨hps_sorted, _, hcross⟩ := hsorted
    have hw : ∀ u ∈ ps, w v ≤ w u := fun u hu ↦ hcross u hu v (List.mem_singleton_self v)
    have hrun : kernelRun M ρ (ps ++ [v]) = kernelStep M ρ (kernelRun M ρ ps) v := by
      simp [kernelRun]
    rw [hrun]
    exact kernelInv_step M hρ (ih hpsE hps_nd hps_sorted) hpsE hvE hvnot hw

end Algorithm1

section Algorithm2AndEquivalence

variable {α : Type*}

/-- Classical Boolean independence predicate for `ρM = matroidUnionPow M ρ`. -/
noncomputable def matroidUnionIndepBool (M : Matroid α) [M.Finite] (ρ : ℕ) (S : Finset α) :
    Bool := by
  classical
  exact decide ((matroidUnionPow M ρ).Indep (S : Set α))

/-- Specification of `matroidUnionIndepBool`. -/
theorem matroidUnionIndepBool_eq_true_iff (M : Matroid α) [M.Finite] (ρ : ℕ) (S : Finset α) :
    matroidUnionIndepBool M ρ S = true ↔ (matroidUnionPow M ρ).Indep (S : Set α) := by
  classical
  simp [matroidUnionIndepBool]

/-- Algorithm 2 (`algo:simple-kernel-construction`, `main.tex:534-546`): greedy selection in
`ρM = matroidUnionPow M ρ` over a vertex list `vs`, directly reusing
`Cslib.Algorithms.Lean.Matroid.greedySelect`. -/
noncomputable def algo2Kernel [DecidableEq α] (M : Matroid α) [M.Finite] (ρ : ℕ) (vs : List α) :
    Finset α :=
  Cslib.Algorithms.Lean.Matroid.greedySelect (matroidUnionIndepBool M ρ) vs

/-- Formula expressing `algo2Kernel` as `greedySelect` on `matroidUnionIndepBool`. -/
theorem algo2Kernel_eq_greedySelect [DecidableEq α] (M : Matroid α) [M.Finite] (ρ : ℕ)
    (vs : List α) :
    algo2Kernel M ρ vs =
      Cslib.Algorithms.Lean.Matroid.greedySelect (matroidUnionIndepBool M ρ) vs := by
  rfl

/-- Inductive partitioning of `V' = X_1 ∪ ... ∪ X_j` into `ρ` pairwise disjoint bases of `V'`
in `M` (`main.tex:555-557`). -/
theorem blocks_exists_partition_isBasis [DecidableEq α] (M : Matroid α) [M.Finite]
    {ρ : ℕ} (hρ : 0 < ρ) {blocks : List (Finset α)}
    (hdisj : blocks.Pairwise Disjoint)
    (hdbs : ∀ (j : ℕ) (hj : j < blocks.length),
      IsDBS (M ／ (blockPrefix blocks j : Set α)) ρ (blocks[j] : Set α)) :
    ∃ B : Fin ρ → Set α,
      (∀ i, M.IsBasis (B i) (blockPrefix blocks blocks.length : Set α)) ∧
      (⋃ i, B i) = (blockPrefix blocks blocks.length : Set α) ∧
      Pairwise (Disjoint on B) := by
  induction blocks using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ ↦ ∅, fun _ ↦ ?_, by simp, fun _ _ _ ↦ Set.disjoint_empty _⟩
    simp
  | append_singleton bs X ih =>
    rw [List.pairwise_append] at hdisj
    obtain ⟨hbs_disj, _, hcross⟩ := hdisj
    have hbs_dbs : ∀ (j : ℕ) (hj : j < bs.length),
        IsDBS (M ／ (blockPrefix bs j : Set α)) ρ (bs[j] : Set α) := fun j hj ↦ by
      have h := hdbs j (by simp; omega)
      rw [blockPrefix_append_of_le bs X (by omega), List.getElem_append_left hj] at h
      exact h
    obtain ⟨B, hBbasis, hBcov, hBdisj⟩ := ih hbs_disj hbs_dbs
    set V' : Finset α := blockPrefix bs bs.length
    have hXDBS : IsDBS (M ／ (V' : Set α)) ρ (X : Set α) := by
      have h := hdbs bs.length (by simp)
      rw [blockPrefix_append_of_le bs X le_rfl, List.getElem_append_right le_rfl] at h
      simpa using h
    have : (M ／ (V' : Set α)).Finite :=
      ⟨M.ground_finite.subset (M.contract_ground_subset_ground _)⟩
    obtain ⟨B', hB'basis, hB'cov, hB'disj⟩ := hXDBS.exists_partition_isBasis hρ
    have hdisj_V'X : Disjoint (V' : Set α) (X : Set α) := by
      rw [Finset.disjoint_coe, Finset.disjoint_left]
      intro x hxV' hxX
      obtain ⟨j, hj, hxj⟩ := (mem_blockPrefix_iff bs bs.length x).mp hxV'
      have hdisj_j : Disjoint bs[j] X := hcross _ (List.getElem_mem (by omega)) X (by simp)
      exact Finset.disjoint_left.mp hdisj_j hxj hxX
    have hV'XE : (V' : Set α) ∪ (X : Set α) ⊆ M.E :=
      Set.union_subset (hBbasis ⟨0, hρ⟩).subset_ground
        (hXDBS.subset_ground.trans (M.contract_ground_subset_ground _))
    have htot_eq : (blockPrefix (bs ++ [X]) (bs ++ [X]).length : Set α) =
        (V' : Set α) ∪ (X : Set α) := by
      simp only [List.length_append, List.length_singleton, blockPrefix_append_succ,
        Finset.coe_union, V']
    rw [htot_eq]
    refine ⟨fun i ↦ B i ∪ B' i, fun i ↦ ?_, ?_, ?_⟩
    · have hind : M.Indep (B i ∪ B' i) := by
        rw [Set.union_comm]
        exact ((hBbasis i).contract_indep_iff.mp (hB'basis i).indep).1
      have hsub : B i ∪ B' i ⊆ (V' : Set α) ∪ (X : Set α) :=
        Set.union_subset_union (hBbasis i).subset (hB'basis i).subset
      have hdisj_i : Disjoint (B i) (B' i) :=
        hdisj_V'X.mono (hBbasis i).subset (hB'basis i).subset
      have hcard : (B i ∪ B' i).ncard = M.rk ((V' : Set α) ∪ (X : Set α)) := by
        rw [Set.ncard_union_eq hdisj_i (hBbasis i).indep.finite (hB'basis i).indep.finite,
          ← (hBbasis i).rk_eq_ncard, ← (hB'basis i).rk_eq_ncard, add_comm, Set.union_comm,
          M.contract_rk_add_rk_eq (V' : Set α) (X : Set α)]
      obtain ⟨J, hJ, hsubJ⟩ := hind.subset_isBasis_of_subset hsub hV'XE
      have hJcard : J.ncard = (B i ∪ B' i).ncard := by
        rw [← hJ.rk_eq_ncard, hcard]
      dsimp only
      exact (Set.eq_of_subset_of_ncard_le hsubJ hJcard.le hJ.indep.finite) ▸ hJ
    · rw [Set.iUnion_union_distrib, hBcov, hB'cov]
    · intro i j hij
      refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr
        ⟨hBdisj hij, hdisj_V'X.mono (hBbasis i).subset (hB'basis j).subset⟩,
        Set.disjoint_union_right.mpr
          ⟨hdisj_V'X.symm.mono (hB'basis i).subset (hBbasis j).subset, hB'disj hij⟩⟩

/-- Key step equivalence (`main.tex:558-561`): under `KernelInv`, a new vertex `v ∈ M.E \ ps` is
not spanned by `V'` in `M` if and only if `V' ∪ C ∪ {v}` is independent in `ρM`. -/
theorem notMem_closure_iff_union_indep [DecidableEq α] (M : Matroid α) [M.Finite]
    {ρ : ℕ} (hρ : 0 < ρ) {w : α → ℝ} {ps : List α} {st : KernelState α}
    (hinv : KernelInv M ρ w ps st) (hpsE : ∀ x ∈ ps, x ∈ M.E)
    {v : α} (hvE : v ∈ M.E) (hvnot : v ∉ ps) :
    v ∉ M.closure (st.kernel : Set α) ↔
      (matroidUnionPow M ρ).Indep ((insert v st.total : Finset α) : Set α) := by
  have htot_sub : ∀ x ∈ st.total, x ∈ ps := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with hxk | hxc
    · obtain ⟨i, hi, hxi⟩ := (mem_blockPrefix_iff st.blocks st.blocks.length x).mp hxk
      exact hinv.blocks_sub _ (List.getElem_mem (by omega)) x hxi
    · exact hinv.cand_sub x hxc
  obtain ⟨B, hBbasis, hBcov, hBdisj⟩ :=
    blocks_exists_partition_isBasis M hρ hinv.disj_blocks hinv.blocks_dbs
  have hkern_card : (st.kernel : Set α).ncard = ρ * M.rk (st.kernel : Set α) := by
    calc (st.kernel : Set α).ncard
        = (⋃ i, B i).ncard := by rw [KernelState.kernel, hBcov]
      _ = ∑ i : Fin ρ, (B i).ncard := by
          rw [Set.ncard_iUnion_of_finite (fun i ↦ (hBbasis i).indep.finite) hBdisj,
            finsum_eq_sum_of_fintype]
      _ = ∑ _ : Fin ρ, M.rk (st.kernel : Set α) :=
          Finset.sum_congr rfl fun i _ ↦ (hBbasis i).rk_eq_ncard.symm
      _ = ρ * M.rk (st.kernel : Set α) := by simp
  constructor
  · intro hvcl
    have : (M ／ (st.kernel : Set α)).Finite :=
      ⟨M.ground_finite.subset (M.contract_ground_subset_ground _)⟩
    have hvnloop : (M ／ (st.kernel : Set α)).IsNonloop v :=
      (Matroid.contract_isNonloop_iff).mpr ⟨hvE, hvcl⟩
    have hCE : (st.cand : Set α) ⊆ (M ／ (st.kernel : Set α)).E := by
      rw [Matroid.contract_ground]
      intro x hx
      exact ⟨hpsE x (hinv.cand_sub x hx),
        fun hxk ↦ Finset.disjoint_left.mp hinv.disj_cand hxk hx⟩
    have hC₁E : insert v (st.cand : Set α) ⊆ (M ／ (st.kernel : Set α)).E :=
      Set.insert_subset hvnloop.mem_ground hCE
    have hall_le := density_insert_le_of_lt (M ／ (st.kernel : Set α)) hρ hCE hinv.cand_lt hvnloop
    let R : Set α := insert v (st.cand : Set α)
    have : ((M ／ (st.kernel : Set α)) ↾ R).Finite :=
      ⟨(M ／ (st.kernel : Set α)).ground_finite.subset hC₁E⟩
    have hpart_cond : ∀ A ⊆ ((M ／ (st.kernel : Set α)) ↾ R).E,
        A.ncard ≤ ρ * ((M ／ (st.kernel : Set α)) ↾ R).rk A := fun A hA ↦ by
      rw [Matroid.restrict_ground_eq] at hA
      rw [(M ／ (st.kernel : Set α)).restrict_rk_eq hA]
      exact (density_le_natCast_iff
        ((M ／ (st.kernel : Set α)).ground_finite.subset (hA.trans hC₁E)) ρ).mp (hall_le A hA)
    obtain ⟨Cpart, hCind, hCcov, _⟩ :=
      (edmonds_partition_iff ((M ／ (st.kernel : Set α)) ↾ R) ρ).mpr hpart_cond
    rw [Matroid.restrict_ground_eq] at hCcov
    rw [matroidUnionPow_indep_iff]
    refine ⟨fun i ↦ B i ∪ Cpart i, fun i ↦ ?_, ?_⟩
    · have hCi : (M ／ (st.kernel : Set α)).Indep (Cpart i) :=
        ((M ／ (st.kernel : Set α)).restrict_indep_iff.mp (hCind i)).1
      dsimp only
      rw [Set.union_comm]
      exact ((hBbasis i).contract_indep_iff.mp hCi).1
    · rw [Set.iUnion_union_distrib, hBcov, hCcov]
      simp only [R, KernelState.total, KernelState.kernel, Finset.coe_insert, Finset.coe_union]
      ext x
      simp only [Set.mem_insert_iff, Set.mem_union]
      tauto
  · intro hind hvcl
    have hvnot_kern : v ∉ (st.kernel : Set α) :=
      fun hvk ↦ hvnot (htot_sub v (Finset.mem_union_left _ hvk))
    have hind_sub : (matroidUnionPow M ρ).Indep (insert v (st.kernel : Set α)) :=
      hind.subset (by
        rw [Finset.coe_insert, KernelState.total, Finset.coe_union]
        exact Set.insert_subset_insert Set.subset_union_left)
    obtain ⟨Is, hIs, hEq⟩ := (matroidUnionPow_indep_iff M).mp hind_sub
    have hrk_eq : M.rk (insert v (st.kernel : Set α)) = M.rk (st.kernel : Set α) :=
      (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_of_finite st.kernel.finite_toSet) hvE).mp hvcl
    have hcard_ins : (insert v (st.kernel : Set α)).ncard = ρ * M.rk (st.kernel : Set α) + 1 := by
      rw [Set.ncard_insert_of_notMem hvnot_kern st.kernel.finite_toSet, hkern_card]
    have hcard_le : (insert v (st.kernel : Set α)).ncard ≤ ρ * M.rk (st.kernel : Set α) := by
      rw [hEq]
      have hfin : ∀ i, (Is i).Finite := fun i ↦ (hIs i).finite
      have hle_sum : (⋃ i : Fin ρ, Is i).ncard ≤ ∑ i : Fin ρ, (Is i).ncard := by
        classical
        have hcoe : (⋃ i : Fin ρ, Is i) =
            ((Finset.univ.biUnion fun i : Fin ρ ↦ (hfin i).toFinset : Finset α) : Set α) := by
          ext x
          simp
        rw [hcoe, Set.ncard_coe_finset]
        calc (Finset.univ.biUnion fun i : Fin ρ ↦ (hfin i).toFinset).card
            ≤ ∑ i : Fin ρ, ((hfin i).toFinset).card := Finset.card_biUnion_le
          _ = ∑ i : Fin ρ, (Is i).ncard := Finset.sum_congr rfl fun i _ ↦ by
                rw [← Set.ncard_coe_finset, (hfin i).coe_toFinset]
      calc (⋃ i : Fin ρ, Is i).ncard
          ≤ ∑ i : Fin ρ, (Is i).ncard := hle_sum
        _ ≤ ∑ _ : Fin ρ, M.rk (insert v (st.kernel : Set α)) :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [← (hIs i).rk_eq_ncard]
              exact M.rk_mono (hEq ▸ Set.subset_iUnion Is i)
        _ = ρ * M.rk (st.kernel : Set α) := by simp [hrk_eq]
    omega

/-- **Proposition (`prop:equiv-algo-kernel`, Part 1, `main.tex:548-563`)**: Algorithm 1 and
Algorithm 2 produce the exact same approximate kernel `V'`. -/
theorem algo1Kernel_eq_algo2Kernel [DecidableEq α] (M : Matroid α) [M.Finite]
    {ρ : ℕ} (hρ : 0 < ρ) {vs : List α}
    (hvsE : ∀ x ∈ vs, x ∈ M.E) (hnodup : vs.Nodup) :
    algo1Kernel M ρ vs = algo2Kernel M ρ vs := by
  induction vs using List.reverseRecOn with
  | nil =>
    simp [algo1Kernel, kernelRun, algo2Kernel, Cslib.Algorithms.Lean.Matroid.greedySelect]
  | append_singleton ps v ih =>
    have hpsE : ∀ x ∈ ps, x ∈ M.E := fun x hx ↦ hvsE x (List.mem_append_left _ hx)
    have hvE : v ∈ M.E := hvsE v (List.mem_append_right _ (List.mem_singleton_self _))
    rw [List.nodup_append] at hnodup
    obtain ⟨hps_nd, _, hdisj⟩ := hnodup
    have hvnot : v ∉ ps := fun hvps ↦ hdisj v hvps v (List.mem_singleton_self v) rfl
    have hinv := kernelRun_inv M hρ (w := fun _ ↦ 0) hpsE hps_nd
      (List.pairwise_iff_forall_sublist.mpr fun _ ↦ le_rfl)
    have heq_ps : (kernelRun M ρ ps).total = algo2Kernel M ρ ps := ih hpsE hps_nd
    have hiff := notMem_closure_iff_union_indep M hρ hinv hpsE hvE hvnot
    simp only [algo1Kernel, kernelRun, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [algo2Kernel, Cslib.Algorithms.Lean.Matroid.greedySelect, List.foldl_append,
      List.foldl_cons, List.foldl_nil, Cslib.Algorithms.Lean.Matroid.greedyStep]
    change (kernelStep M ρ (kernelRun M ρ ps) v).total =
      if matroidUnionIndepBool M ρ (insert v (algo2Kernel M ρ ps)) = true then
        insert v (algo2Kernel M ρ ps) else algo2Kernel M ρ ps
    rw [← heq_ps]
    by_cases hcl : v ∈ M.closure ((kernelRun M ρ ps).kernel : Set α)
    · have hnot : matroidUnionIndepBool M ρ (insert v (kernelRun M ρ ps).total) ≠ true :=
        fun ht ↦ hiff.mpr ((matroidUnionIndepBool_eq_true_iff M ρ _).mp ht) hcl
      rw [kernelStep_of_mem_closure M ρ _ hcl, ite_eq_right hnot]
    · have hind : matroidUnionIndepBool M ρ (insert v (kernelRun M ρ ps).total) = true :=
        (matroidUnionIndepBool_eq_true_iff M ρ _).mpr (hiff.mp hcl)
      rw [kernelStep_total_of_notMem_closure M ρ _ hcl, ite_eq_left hind]

/-- **Proposition (`prop:equiv-algo-kernel`, Part 2, `main.tex:549-564`)**: when `vs` enumerates
`M.E` in non-increasing order of nonnegative weights `w`, the kernel produced by Algorithm 2 (and
hence Algorithm 1) is a maximum-weight independent set in `ρM`. -/
theorem algo2Kernel_isMaxWeightIndep [DecidableEq α] (M : Matroid α) [M.Finite]
    (ρ : ℕ) {w : α → ℝ} {vs : List α}
    (hvsE : {x | x ∈ vs} = M.E)
    (hsorted : vs.Pairwise fun a b ↦ w b ≤ w a)
    (hnonneg : ∀ x ∈ vs, 0 ≤ w x) :
    IsMaxWeightIndep (matroidUnionPow M ρ) w (algo2Kernel M ρ vs) := by
  have hspec := matroidUnionIndepBool_eq_true_iff M ρ
  refine isMaxWeightIndep_iff.mpr ⟨?_, ?_⟩
  · exact Cslib.Algorithms.Lean.Matroid.greedySelect_indep hspec vs
  · intro I hI
    have hIsub : (I : Set α) ⊆ {x | x ∈ vs} := by
      rw [hvsE, ← matroidUnionPow_ground M ρ]
      exact hI.subset_ground
    exact Cslib.Algorithms.Lean.Matroid.sum_le_greedySelect_of_indep hspec w hsorted hnonneg
      hI hIsub

/-- Combined statement of Proposition `prop:equiv-algo-kernel` for Algorithm 1. -/
theorem algo1Kernel_isMaxWeightIndep [DecidableEq α] (M : Matroid α) [M.Finite]
    {ρ : ℕ} (hρ : 0 < ρ) {w : α → ℝ} {vs : List α}
    (hvsE : {x | x ∈ vs} = M.E) (hnodup : vs.Nodup)
    (hsorted : vs.Pairwise fun a b ↦ w b ≤ w a)
    (hnonneg : ∀ x ∈ vs, 0 ≤ w x) :
    IsMaxWeightIndep (matroidUnionPow M ρ) w (algo1Kernel M ρ vs) := by
  rw [algo1Kernel_eq_algo2Kernel M hρ (fun x hx ↦ hvsE ▸ hx) hnodup]
  exact algo2Kernel_isMaxWeightIndep M ρ hvsE hsorted hnonneg

end Algorithm2AndEquivalence

section GreedyTieBreaking

variable {α : Type*}

private lemma greedySelect_eq_of_isBase_of_order [DecidableEq α]
    {N : Matroid α} [N.Finite] {indep : Finset α → Bool}
    (hN : ∀ S : Finset α, indep S = true ↔ N.Indep (S : Set α))
    {w : α → ℝ} {B : Finset α} (hBbase : N.IsBase (B : Set α))
    (hBmax : ∀ I : Finset α, N.IsBase (I : Set α) → ∑ x ∈ I, w x ≤ ∑ x ∈ B, w x)
    {vs : List α} (hvsE : {x | x ∈ vs} = N.E) (hnodup : vs.Nodup)
    (hord : vs.Pairwise fun a b ↦ w b < w a ∨ (w b = w a ∧ (b ∈ B → a ∈ B))) :
    Cslib.Algorithms.Lean.Matroid.greedySelect indep vs = B := by
  have hprefix : ∀ (l : List α), l <+: vs →
      Cslib.Algorithms.Lean.Matroid.greedySelect indep l = B.filter (· ∈ l) := by
    intro l hl
    induction l using List.reverseRecOn with
    | nil =>
      simp [Cslib.Algorithms.Lean.Matroid.greedySelect]
    | append_singleton ps y ih =>
      have hps_pref : ps <+: vs := (List.prefix_append ps [y]).trans hl
      have hGeq : Cslib.Algorithms.Lean.Matroid.greedySelect indep ps = B.filter (· ∈ ps) :=
        ih hps_pref
      have hGsubB : Cslib.Algorithms.Lean.Matroid.greedySelect indep ps ⊆ B := by
        rw [hGeq]; exact Finset.filter_subset _ _
      simp only [Cslib.Algorithms.Lean.Matroid.greedySelect, List.foldl_append,
        List.foldl_cons, List.foldl_nil, Cslib.Algorithms.Lean.Matroid.greedyStep]
      change (if indep (insert y (Cslib.Algorithms.Lean.Matroid.greedySelect indep ps)) = true then
          insert y (Cslib.Algorithms.Lean.Matroid.greedySelect indep ps)
        else Cslib.Algorithms.Lean.Matroid.greedySelect indep ps) =
        B.filter (· ∈ ps ++ [y])
      by_cases hyB : y ∈ B
      · have hind : N.Indep ((insert y (Cslib.Algorithms.Lean.Matroid.greedySelect indep ps) :
            Finset α) : Set α) :=
          hBbase.indep.subset (Finset.coe_subset.mpr (Finset.insert_subset hyB hGsubB))
        rw [ite_eq_left ((hN _).mpr hind), hGeq]
        ext z
        simp only [Finset.mem_insert, Finset.mem_filter, List.mem_append, List.mem_singleton]
        constructor
        · rintro (rfl | ⟨hzB, hzps⟩)
          · exact ⟨hyB, Or.inr rfl⟩
          · exact ⟨hzB, Or.inl hzps⟩
        · rintro ⟨hzB, hzps | rfl⟩
          · exact Or.inr ⟨hzB, hzps⟩
          · exact Or.inl rfl
      · have hnotind : ¬ N.Indep ((insert y (Cslib.Algorithms.Lean.Matroid.greedySelect indep ps) :
            Finset α) : Set α) := by
          intro hind
          have hyE : y ∈ N.E := by
            rw [← hvsE]
            exact hl.subset (List.mem_append_right _ (List.mem_singleton_self y))
          have hsub_yB : ((insert y (Cslib.Algorithms.Lean.Matroid.greedySelect indep ps) :
              Finset α) : Set α) ⊆ insert y (B : Set α) := by
            rw [Finset.coe_insert]
            exact Set.insert_subset_insert (Finset.coe_subset.mpr hGsubB)
          obtain ⟨B', hB'basis, hsubB'⟩ :=
            hind.subset_isBasis_of_subset hsub_yB (Set.insert_subset hyE hBbase.subset_ground)
          have hB'base : N.IsBase B' := by
            have hrk : N.rk (insert y (B : Set α)) = N.rank := by
              apply le_antisymm (N.rk_le_rank _)
              rw [← hBbase.ncard_eq_rank, ← hBbase.indep.rk_eq_ncard]
              exact N.rk_mono (Set.subset_insert y _)
            have hB'card : B'.ncard = N.rank := by
              rw [← hB'basis.rk_eq_ncard, hrk]
            obtain ⟨B'', hB'', hsub''⟩ := hB'basis.indep.exists_isBase_superset
            exact (Set.eq_of_subset_of_ncard_le hsub''
              (by rw [hB''.ncard_eq_rank, hB'card]) hB''.finite) ▸ hB''
          let B'f : Finset α := hB'base.finite.toFinset
          have hB'f_coe : (B'f : Set α) = B' := hB'base.finite.coe_toFinset
          have hB'f_sub : B'f ⊆ insert y B := by
            rw [← Finset.coe_subset, hB'f_coe, Finset.coe_insert]
            exact hB'basis.subset
          have hyB'f : y ∈ B'f := by
            rw [← Finset.mem_coe, hB'f_coe]
            exact hsubB' (by simp)
          have hB'f_card : B'f.card = B.card := by
            rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, hB'f_coe,
              hB'base.ncard_eq_rank, hBbase.ncard_eq_rank]
          have hsdiff_card : ((insert y B) \ B'f).card = 1 := by
            have h1 := Finset.card_sdiff_add_card_eq_card hB'f_sub
            rw [Finset.card_insert_of_notMem hyB, hB'f_card] at h1
            omega
          obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hsdiff_card
          have hxmem : x ∈ (insert y B) \ B'f := hx_eq ▸ Finset.mem_singleton_self x
          obtain ⟨hxyB, hxnotB'f⟩ := Finset.mem_sdiff.mp hxmem
          have hxy : x ≠ y := fun h ↦ hxnotB'f (h ▸ hyB'f)
          have hxB : x ∈ B := (Finset.mem_insert.mp hxyB).resolve_left hxy
          have hxnotG : x ∉ Cslib.Algorithms.Lean.Matroid.greedySelect indep ps := fun hxG ↦
            hxnotB'f (by
              rw [← Finset.mem_coe, hB'f_coe]
              exact hsubB' (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hxG)))
          have hxnotps : x ∉ ps := fun hxps ↦
            hxnotG (by rw [hGeq]; exact Finset.mem_filter.mpr ⟨hxB, hxps⟩)
          have hxvs : x ∈ vs := by
            have hxE : x ∈ N.E := hBbase.subset_ground (Finset.mem_coe.mpr hxB)
            rw [← hvsE] at hxE
            exact hxE
          obtain ⟨tl, rfl⟩ := hl
          have hxtl : x ∈ tl := by
            rcases List.mem_append.mp hxvs with hx1 | hxtl
            · rcases List.mem_append.mp hx1 with hxps | hxy'
              · exact absurd hxps hxnotps
              · exact absurd (List.mem_singleton.mp hxy') hxy
            · exact hxtl
          rw [List.pairwise_append] at hord
          have hyx : w x < w y ∨ (w x = w y ∧ (x ∈ B → y ∈ B)) :=
            hord.2.2 y (List.mem_append_right _ (List.mem_singleton_self y)) x hxtl
          have hwx_lt : w x < w y := by
            rcases hyx with hlt | ⟨_, himp⟩
            · exact hlt
            · exact absurd (himp hxB) hyB
          have hB'f_eq : B'f = insert y (B.erase x) := by
            ext z
            simp only [Finset.mem_insert, Finset.mem_erase]
            constructor
            · intro hz
              have hzyB := hB'f_sub hz
              rcases Finset.mem_insert.mp hzyB with rfl | hzB
              · exact Or.inl rfl
              · exact Or.inr ⟨fun hzx ↦ hxnotB'f (hzx ▸ hz), hzB⟩
            · rintro (rfl | ⟨hzx, hzB⟩)
              · exact hyB'f
              · by_contra hznot
                have hzsdiff : z ∈ (insert y B) \ B'f :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hzB, hznot⟩
                rw [hx_eq, Finset.mem_singleton] at hzsdiff
                exact hzx hzsdiff
          have hsum_gt : ∑ z ∈ B, w z < ∑ z ∈ B'f, w z := by
            rw [hB'f_eq, Finset.sum_insert (by simp [hyB])]
            have hadd := Finset.add_sum_erase B w hxB
            linarith
          have hle := hBmax B'f (hB'f_coe ▸ hB'base)
          linarith
        have hnottrue : indep (insert y (Cslib.Algorithms.Lean.Matroid.greedySelect indep ps)) ≠
            true := fun ht ↦ hnotind ((hN _).mp ht)
        rw [ite_eq_right hnottrue, hGeq]
        ext z
        simp only [Finset.mem_filter, List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨hzB, hzps⟩; exact ⟨hzB, Or.inl hzps⟩
        · rintro ⟨hzB, hzps | rfl⟩
          · exact ⟨hzB, hzps⟩
          · exact absurd hzB hyB
  have hfull := hprefix vs (List.prefix_refl vs)
  rw [hfull]
  ext z
  simp only [Finset.mem_filter, and_iff_left_iff_imp]
  intro hzB
  have hzE : z ∈ N.E := hBbase.subset_ground (Finset.mem_coe.mpr hzB)
  rw [← hvsE] at hzE
  exact hzE

/-- **Edmonds' Greedy Characterization of Maximum-Weight Bases** (`main.tex:569`, Edmonds 1971):
for any finite matroid `N`, weight function `w : α → ℝ`, and maximum-weight basis `B` of `N`,
there exists a duplicate-free ordering `vs` of `N.E` in non-increasing order of `w` such that
`greedySelect` on `vs` produces `B`. -/
theorem exists_sorted_list_greedySelect_eq_of_isBase [DecidableEq α]
    (N : Matroid α) [N.Finite] {indep : Finset α → Bool}
    (hN : ∀ S : Finset α, indep S = true ↔ N.Indep (S : Set α))
    (w : α → ℝ) {B : Finset α} (hBbase : N.IsBase (B : Set α))
    (hBmax : ∀ I : Finset α, N.IsBase (I : Set α) → ∑ x ∈ I, w x ≤ ∑ x ∈ B, w x) :
    ∃ vs : List α,
      {x | x ∈ vs} = N.E ∧ vs.Nodup ∧ (vs.Pairwise fun a b ↦ w b ≤ w a) ∧
        Cslib.Algorithms.Lean.Matroid.greedySelect indep vs = B := by
  classical
  let E : Finset α := N.ground_finite.toFinset
  let leR : α → α → Bool := fun a b ↦ decide (w b < w a ∨ (w b = w a ∧ (b ∈ B → a ∈ B)))
  let vs : List α := E.toList.mergeSort leR
  have hperm : vs.Perm E.toList := List.mergeSort_perm E.toList leR
  have hvsE : {x | x ∈ vs} = N.E := by
    ext x
    simp only [Set.mem_ofPred_eq, hperm.mem_iff, Finset.mem_toList, E, Set.Finite.mem_toFinset]
  have hnodup : vs.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList E)
  have htrans : ∀ a b c : α, leR a b = true → leR b c = true → leR a c = true := by
    intro a b c hab hbc
    simp only [leR, decide_eq_true_eq] at hab hbc ⊢
    rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
    · exact Or.inl (lt_trans h2 h1)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1 ▸ h2)
    · exact Or.inr ⟨h2.trans h1, fun hc ↦ h1' (h2' hc)⟩
  have htotal : ∀ a b : α, (leR a b || leR b a) = true := by
    intro a b
    simp only [leR, Bool.or_eq_true, decide_eq_true_eq]
    rcases lt_trichotomy (w b) (w a) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · by_cases ha : a ∈ B
      · exact Or.inl (Or.inr ⟨heq, fun _ ↦ ha⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, fun ha' ↦ absurd ha' ha⟩)
    · exact Or.inr (Or.inl hgt)
  have hord_bool : vs.Pairwise fun a b ↦ leR a b = true :=
    List.pairwise_mergeSort htrans htotal E.toList
  have hord : vs.Pairwise fun a b ↦ w b < w a ∨ (w b = w a ∧ (b ∈ B → a ∈ B)) :=
    hord_bool.imp fun h ↦ decide_eq_true_eq.mp h
  have hsorted : vs.Pairwise fun a b ↦ w b ≤ w a :=
    hord.imp fun h ↦ h.elim le_of_lt fun h2 ↦ h2.1.le
  exact ⟨vs, hvsE, hnodup, hsorted,
    greedySelect_eq_of_isBase_of_order hN hBbase hBmax hvsE hnodup hord⟩

end GreedyTieBreaking

end Papers.arxiv_2308_06520
