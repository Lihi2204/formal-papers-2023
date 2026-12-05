module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Sen, Kenneth Goodenough, Don
   Towsley, "Multipartite Entanglement Distribution in Quantum Networks using Subgraph
   Complementations", arXiv:2308.13700, https://arxiv.org/abs/2308.13700, DOI:
   https://doi.org/10.22331/q-2025-11-17-1911. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2308_13700.Defs
public import Papers.arxiv_2308_13700.MinRank

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Table 1 Graph Families: Complete Multipartite and Repeater Graphs

Formalizes the complete bipartite, complete $m$-partite, and repeater graph rows of Table 1 in
Section 4.2 of `arXiv:2308.13700` (`main.tex:179, 206-210, 329`):

- **Complete bipartite graphs**: `scNumber_completeBipartiteGraph_le_three` ($\le 3$),
  counterexample `scNumber_completeBipartiteGraph_fin2` ($\mathbb{c}_2(K_{2,2}) = 2$), and exact
  value `scNumber_completeBipartiteGraph_eq_three` ($\mathbb{c}_2(K_{a,b}) = 3$ for $a, b \ge 3$).
- **Complete $m$-partite graphs**: universal upper bound `scNumber_completeMultipartiteGraph_le`
  ($\le m + 1$), improved odd-$m$ bound `scNumber_completeMultipartiteGraph_le_of_odd` ($\le m$),
  counterexample `scNumber_completeMultipartiteGraph_fin3_le_three`
  ($\mathbb{c}_2(K_{3,3,3}) \le 3$), and sharp classification
  `scNumber_completeMultipartiteGraph_of_card_ge_three` ($m + 1$ for even
  $m \ge 2$ and $m$ for odd $m \ge 3$ when every part has size $\ge 3$).
- **Repeater graphs**: clarifies the biclique repeater graph $K_{m,m}$ (`≤ 3`) against the
  leaf-attached corona repeater graph $K_m \circ K_1$ (`coronaRepeaterGraph`, lower bound
  `le_scNumber_coronaRepeaterGraph`: $\mathbb{c}_2(K_m \circ K_1) \ge m$).
-/

public section

universe u v

namespace Papers.arxiv_2308_13700

open scoped Matrix

private lemma zmod2_eq_zero_or_one_mp (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_add_self_mp (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private lemma zmod2_mul_self_mp (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl

private noncomputable def indVecMP {V : Type*} (A : Finset V) : V → ZMod 2 :=
  fun u ↦ by classical exact if u ∈ A then 1 else 0

private lemma indVecMP_apply {V : Type*} [DecidableEq V] (A : Finset V) (u : V) :
    indVecMP A u = if u ∈ A then 1 else 0 := by
  classical
  simp [indVecMP]

private lemma vecMulVec_mulVec_mp {V : Type*} [Fintype V] (u v w : V → ZMod 2) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    mul_assoc]
  rw [← Finset.mul_sum, mul_comm]

private lemma rank_vecMulVec_le_one_mp {V : Type*} [Fintype V] (v w : V → ZMod 2) :
    (Matrix.vecMulVec v w).rank ≤ 1 := by
  classical
  have hle : LinearMap.range (Matrix.vecMulVec v w).mulVecLin ≤ Submodule.span (ZMod 2) {v} := by
    rintro _ ⟨x, rfl⟩
    change Matrix.vecMulVec v w *ᵥ x ∈ _
    rw [vecMulVec_mulVec_mp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  calc (Matrix.vecMulVec v w).rank
      = Module.finrank (ZMod 2) (LinearMap.range (Matrix.vecMulVec v w).mulVecLin) := rfl
    _ ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({v} : Set (V → ZMod 2))) :=
        Submodule.finrank_mono hle
    _ ≤ 1 := by
        simpa using finrank_span_le_card ({v} : Set (V → ZMod 2))

private lemma rank_add_le_rank_add_rank_mp {V : Type*} [Fintype V] (A B : Matrix V V (ZMod 2)) :
    (A + B).rank ≤ A.rank + B.rank := by
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    change (A + B) *ᵥ x ∈ _
    rw [Matrix.add_mulVec]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hmono := Submodule.finrank_mono hle
  change (A + B).rank ≤
    Module.finrank (ZMod 2) ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) at hmono
  change Module.finrank (ZMod 2) ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) + _ =
    A.rank + B.rank at hsup
  omega

private lemma rank_sum_vecMulVec_le_mp {V : Type*} [Fintype V] {ι : Type*} (s : Finset ι)
    (f : ι → V → ZMod 2) :
    (∑ i ∈ s, Matrix.vecMulVec (f i) (f i)).rank ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.card_empty]
    have h0 : (0 : Matrix V V (ZMod 2)).rank = 0 := by
      rw [Matrix.rank, Submodule.finrank_eq_zero]
      ext x
      simp
    exact h0.le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    calc (Matrix.vecMulVec (f a) (f a) + ∑ i ∈ s, Matrix.vecMulVec (f i) (f i)).rank
        ≤ (Matrix.vecMulVec (f a) (f a)).rank + (∑ i ∈ s, Matrix.vecMulVec (f i) (f i)).rank :=
          rank_add_le_rank_add_rank_mp _ _
      _ ≤ 1 + s.card := Nat.add_le_add (rank_vecMulVec_le_one_mp _ _) ih
      _ = s.card + 1 := Nat.add_comm 1 s.card

/-- **Table 1 & Section 4.2 — Complete Bipartite Graph Upper Bound (`main.tex:179, 206`)**:
For every complete bipartite graph $K_{a,b}$, the 3-subset system $\{P_1 \cup P_2, P_1, P_2\}$
gives $\mathbb{c}_2(K_{a,b}) \le 3$. -/
theorem scNumber_completeBipartiteGraph_le_three (A B : Type*) [Finite A] [Finite B] :
    scNumber (completeBipartiteGraph A B) ≤ 3 := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  let P₁ : Finset (A ⊕ B) := Finset.univ.image Sum.inl
  let P₂ : Finset (A ⊕ B) := Finset.univ.image Sum.inr
  let U : Finset (A ⊕ B) := Finset.univ
  have hfold : subgraphCompl (subgraphCompl (subgraphCompl ⊥ (U : Set _)) (P₁ : Set _))
      (P₂ : Set _) = completeBipartiteGraph A B := by
    ext x y
    simp only [subgraphCompl_adj, SimpleGraph.bot_adj, U, P₁, P₂, Finset.coe_univ, Set.mem_univ,
      Finset.mem_coe, Finset.mem_image, true_and, completeBipartiteGraph_adj]
    cases x <;> cases y <;> simp
  have h1 := scNumber_subgraphCompl_le (subgraphCompl (subgraphCompl ⊥ (U : Set _)) (P₁ : Set _)) P₂
  have h2 := scNumber_subgraphCompl_le (subgraphCompl ⊥ (U : Set _)) P₁
  have h3 := scNumber_subgraphCompl_le (⊥ : SimpleGraph (A ⊕ B)) U
  rw [hfold] at h1
  rw [scNumber_bot] at h3
  omega

/-- **Table 1 — Complete $m$-Partite Graph Upper Bound (`main.tex:208`)**:
Every complete $m$-partite graph satisfies $\mathbb{c}_2(K_{n_1, \dots, n_m}) \le m + 1$ via
$\{V, P_1, \dots, P_m\}$. -/
theorem scNumber_completeMultipartiteGraph_le {ι : Type*} [Fintype ι] (W : ι → Type*)
    [∀ i, Finite (W i)] :
    scNumber (SimpleGraph.completeMultipartiteGraph W) ≤ Fintype.card ι + 1 := by
  classical
  have : ∀ i, Fintype (W i) := fun i ↦ Fintype.ofFinite (W i)
  let part (i : ι) : Finset (Σ j, W j) := Finset.univ.filter fun x ↦ x.1 = i
  have hsub : ∀ (l : List ι), l.Nodup → ∀ x y : Σ j, W j,
      (l.foldl (fun G i ↦ subgraphCompl G (SetLike.coe (part i)))
          (subgraphCompl ⊥ (SetLike.coe (Finset.univ : Finset (Σ j, W j))))).Adj x y ↔
        x ≠ y ∧ ¬ (x.1 = y.1 ∧ x.1 ∈ l) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _ x y
      simp
    | append_singleton l i ih =>
      intro hnod x y
      rw [List.nodup_append] at hnod
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, subgraphCompl_adj, ih hnod.1]
      by_cases hxy : x = y
      · simp [hxy]
      · simp only [hxy, ne_eq, not_false_eq_true, true_and, Finset.mem_coe, part,
          Finset.mem_filter, Finset.mem_univ, List.mem_append, List.mem_singleton]
        have hi_not : i ∉ l := fun h ↦ hnod.2.2 i h i (by simp) rfl
        by_cases hx : x.1 = i <;> by_cases hy : y.1 = i
        · simp [hx, hy, hi_not]
        · simp [hx, hy, Ne.symm hy]
        · simp [hx, hy]
        · simp [hx, hy]
  have hbuild : ∀ (l : List (Finset (Σ j, W j))) (G : SimpleGraph (Σ j, W j)),
      scNumber (l.foldl (fun H (A : Finset (Σ j, W j)) ↦ subgraphCompl H (SetLike.coe A)) G) ≤
        scNumber G + l.length := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro G; simp
    | append_singleton l A ih =>
      intro G
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_singleton]
      exact (scNumber_subgraphCompl_le _ A).trans (by have := ih G; omega)
  have hfinal :
      (Finset.univ.toList.map part).foldl
          (fun G (A : Finset (Σ j, W j)) ↦ subgraphCompl G (SetLike.coe A))
          (subgraphCompl ⊥ (SetLike.coe (Finset.univ : Finset (Σ j, W j)))) =
        SimpleGraph.completeMultipartiteGraph W := by
    rw [List.foldl_map]
    ext x y
    rw [hsub Finset.univ.toList Finset.univ.nodup_toList x y]
    simp only [Finset.mem_toList, Finset.mem_univ, and_true,
      SimpleGraph.completeMultipartiteGraph, SimpleGraph.comap_adj, SimpleGraph.top_adj]
    constructor
    · exact fun h ↦ h.2
    · intro h; exact ⟨fun heq ↦ h (congrArg Sigma.fst heq), h⟩
  rw [← hfinal]
  have h1 := hbuild (Finset.univ.toList.map part)
    (subgraphCompl ⊥ (SetLike.coe (Finset.univ : Finset (Σ j, W j))))
  have h2 := scNumber_subgraphCompl_le (⊥ : SimpleGraph (Σ j, W j)) Finset.univ
  rw [List.length_map, Finset.length_toList, Finset.card_univ] at h1
  rw [scNumber_bot] at h2
  omega

/-- **Table 1 — Improved Bound for Odd Complete $m$-Partite Graphs (`main.tex:208`)**:
When `Fintype.card ι` is odd, the `m` sets `{V \ P_i : i ∈ ι}` form an SC system of size `m`,
proving $\mathbb{c}_2(K_{n_1, \dots, n_m}) \le m < m + 1$. -/
theorem scNumber_completeMultipartiteGraph_le_of_odd {ι : Type*} [Fintype ι] (W : ι → Type*)
    [∀ i, Finite (W i)] (hodd : Odd (Fintype.card ι)) :
    scNumber (SimpleGraph.completeMultipartiteGraph W) ≤ Fintype.card ι := by
  classical
  have : ∀ i, Fintype (W i) := fun i ↦ Fintype.ofFinite (W i)
  let complPart (i : ι) : Finset (Σ j, W j) := Finset.univ.filter fun x ↦ x.1 ≠ i
  have hfold : ∀ (l : List ι) (x y : Σ j, W j),
      (l.foldl (fun G i ↦ subgraphCompl G (SetLike.coe (complPart i))) ⊥).Adj x y ↔
        x ≠ y ∧ Odd (l.countP fun i ↦ decide (x.1 ≠ i ∧ y.1 ≠ i)) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro x y; simp
    | append_singleton l i ih =>
      intro x y
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, subgraphCompl_adj, ih,
        List.countP_append, List.countP_cons, List.countP_nil]
      by_cases hxy : x = y
      · simp [hxy]
      · simp only [hxy, ne_eq, not_false_eq_true, true_and, Finset.mem_coe, complPart,
          Finset.mem_filter, Finset.mem_univ, decide_eq_true_eq]
        by_cases hcond : x.1 ≠ i ∧ y.1 ≠ i
        · simp [hcond, Nat.odd_add_one]
        · simp [hcond]
  have hfinal :
      (Finset.univ.toList.map complPart).foldl
          (fun G (A : Finset (Σ j, W j)) ↦ subgraphCompl G (SetLike.coe A)) ⊥ =
        SimpleGraph.completeMultipartiteGraph W := by
    rw [List.foldl_map]
    ext x y
    rw [hfold]
    simp only [SimpleGraph.completeMultipartiteGraph, SimpleGraph.comap_adj, SimpleGraph.top_adj]
    have hcount :
        (Finset.univ.toList.countP fun i ↦ decide (x.1 ≠ i ∧ y.1 ≠ i)) =
          (Finset.univ.filter fun i : ι ↦ x.1 ≠ i ∧ y.1 ≠ i).card := by
      rw [List.countP_eq_length_filter]
      have hnod : (Finset.univ.toList.filter fun i ↦ decide (x.1 ≠ i ∧ y.1 ≠ i)).Nodup :=
        Finset.univ.nodup_toList.filter _
      rw [← List.toFinset_card_of_nodup hnod]
      apply congrArg Finset.card
      ext i; simp
    rw [hcount]
    by_cases hfst : x.1 = y.1
    · have hfilt : (Finset.univ.filter fun i : ι ↦ x.1 ≠ i ∧ y.1 ≠ i) =
          Finset.univ.erase x.1 := by
        ext i; simp [hfst, eq_comm]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      rcases hodd with ⟨k, hk⟩
      have heven : ¬ Odd (2 * k) := Nat.not_odd_iff_even.mpr ⟨k, by omega⟩
      rw [hk, Nat.add_sub_cancel]
      simp [hfst, heven]
    · have hxy : x ≠ y := fun h ↦ hfst (congrArg Sigma.fst h)
      have hfilt : (Finset.univ.filter fun i : ι ↦ x.1 ≠ i ∧ y.1 ≠ i) =
          (Finset.univ.erase x.1).erase y.1 := by
        ext i; simp [eq_comm, and_comm]
      have hy_mem : y.1 ∈ (Finset.univ : Finset ι).erase x.1 :=
        Finset.mem_erase.mpr ⟨Ne.symm hfst, Finset.mem_univ _⟩
      rw [hfilt, Finset.card_erase_of_mem hy_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]
      rcases hodd with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by
        have h2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨x.1, y.1, hfst⟩
        omega
      have hodd2 : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel]
      simp [hxy, hfst, hodd2]
  have hbuild : ∀ (l : List (Finset (Σ j, W j))) (G : SimpleGraph (Σ j, W j)),
      scNumber (l.foldl (fun H (A : Finset (Σ j, W j)) ↦ subgraphCompl H (SetLike.coe A)) G) ≤
        scNumber G + l.length := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro G; simp
    | append_singleton l A ih =>
      intro G
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_singleton]
      exact (scNumber_subgraphCompl_le _ A).trans (by have := ih G; omega)
  rw [← hfinal]
  have h1 := hbuild (Finset.univ.toList.map complPart) ⊥
  rw [scNumber_bot, zero_add, List.length_map, Finset.length_toList] at h1
  exact h1

/-- **Table 1 Counterexample ($K_{2,2}$ / $m = 2$, `main.tex:179, 208`)**:
`completeBipartiteGraph (Fin 2) (Fin 2)` has $\mathbb{c}_2(K_{2,2}) = 2 \ne 3 = 2 + 1$. -/
theorem scNumber_completeBipartiteGraph_fin2 :
    scNumber (completeBipartiteGraph (Fin 2) (Fin 2)) = 2 := by
  let S : Finset (Finset (Fin 2 ⊕ Fin 2)) :=
    { {Sum.inl 0, Sum.inr 0, Sum.inr 1}, {Sum.inl 1, Sum.inr 0, Sum.inr 1} }
  have hsys : IsSCSystem (completeBipartiteGraph (Fin 2) (Fin 2)) S := by
    rw [isSCSystem_iff]
    ext u v
    rw [scSystemGraph_adj, completeBipartiteGraph_adj]
    rcases u with a | b <;> rcases v with c | d
    · fin_cases a <;> fin_cases c <;> decide
    · fin_cases a <;> fin_cases d <;> decide
    · fin_cases b <;> fin_cases c <;> decide
    · fin_cases b <;> fin_cases d <;> decide
  have hle : scNumber (completeBipartiteGraph (Fin 2) (Fin 2)) ≤ 2 :=
    (scNumber_le_card hsys).trans (by decide)
  have hge : 2 ≤ scNumber (completeBipartiteGraph (Fin 2) (Fin 2)) := by
    rw [le_scNumber_iff]
    intro T hT
    rw [isSCSystem_iff] at hT
    by_contra hlt
    have h01 : T.card = 0 ∨ T.card = 1 := by omega
    rcases h01 with h0 | h1
    · rw [Finset.card_eq_zero] at h0; subst h0
      have hadj : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (Sum.inl 0) (Sum.inr 0) := by simp
      rw [← hT, scSystemGraph_empty] at hadj
      exact hadj
    · obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp h1
      have h00 : (scSystemGraph {A}).Adj (Sum.inl 0) (Sum.inr 0) := by rw [hT]; simp
      have h10 : (scSystemGraph {A}).Adj (Sum.inl 1) (Sum.inr 0) := by rw [hT]; simp
      have h01' : ¬ (scSystemGraph {A}).Adj (Sum.inl 0) (Sum.inl 1) := by rw [hT]; simp
      rw [scSystemGraph_singleton, subgraphCompl_adj] at h00 h10 h01'
      have hmem0 : Sum.inl (0 : Fin 2) ∈ SetLike.coe A := by
        by_contra h; exact h00.2.mpr (fun hm ↦ h hm.1)
      have hmem1 : Sum.inl (1 : Fin 2) ∈ SetLike.coe A := by
        by_contra h; exact h10.2.mpr (fun hm ↦ h hm.1)
      exact h01' ⟨by decide, by simp [hmem0, hmem1]⟩
  omega

/-- **Table 1 Counterexample ($K_{3,3,3}$ / odd $m = 3$, `main.tex:208`)**:
Even when every part has size `≥ 3`, the complete 3-partite graph $K_{3,3,3}$ satisfies
$\mathbb{c}_2(K_{3,3,3}) \le 3 < 4 = 3 + 1$, refuting Table 1's unqualified equality `m + 1`. -/
theorem scNumber_completeMultipartiteGraph_fin3_le_three :
    scNumber (SimpleGraph.completeMultipartiteGraph fun _ : Fin 3 ↦ Fin 3) ≤ 3 := by
  simpa using scNumber_completeMultipartiteGraph_le_of_odd (fun _ : Fin 3 ↦ Fin 3)
    (by decide : Odd (Fintype.card (Fin 3)))

/-- Helper lower bound on `rank (A + D)` for a complete $m$-partite graph with all part sizes
`≥ 3` and any nonzero binary diagonal `D`. -/
private lemma rank_completeMultipartite_add_diag_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ι → Type*) [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (hcard : ∀ i : ι, 3 ≤ Fintype.card (W i)) (d : (Σ i, W i) → ZMod 2) (hd : d ≠ 0) :
    let G := SimpleGraph.completeMultipartiteGraph W
    Fintype.card ι + (if Even (Fintype.card ι) then 1 else 0) ≤
      (G.adjMatrix (ZMod 2) + Matrix.diagonal d).rank := by
  classical
  intro G
  let M : Matrix (Σ i, W i) (Σ i, W i) (ZMod 2) := G.adjMatrix (ZMod 2) + Matrix.diagonal d
  let I₂ : Finset ι := Finset.univ.filter fun i ↦ ∀ w : W i, d ⟨i, w⟩ = 1
  let I₁ : Finset ι := Finset.univ.filter fun i ↦
    (∃ w : W i, d ⟨i, w⟩ = 1) ∧ (∃ w : W i, d ⟨i, w⟩ = 0)
  let I₀ : Finset ι := Finset.univ.filter fun i ↦ ∀ w : W i, d ⟨i, w⟩ = 0
  have hpart : ∀ i : ι, i ∈ I₂ ∨ i ∈ I₁ ∨ i ∈ I₀ := by
    intro i
    by_cases h1 : ∃ w : W i, d ⟨i, w⟩ = 1
    · by_cases h0 : ∃ w : W i, d ⟨i, w⟩ = 0
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1, h0⟩))
      · left
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun w ↦ ?_⟩
        rcases zmod2_eq_zero_or_one_mp (d ⟨i, w⟩) with hdw | hdw
        · exact (h0 ⟨w, hdw⟩).elim
        · exact hdw
    · right; right
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun w ↦ ?_⟩
      rcases zmod2_eq_zero_or_one_mp (d ⟨i, w⟩) with hdw | hdw
      · exact hdw
      · exact (h1 ⟨w, hdw⟩).elim
  have hdisj21 : Disjoint I₂ I₁ := Finset.disjoint_left.mpr fun i h2 h1 ↦ by
    obtain ⟨w, hw0⟩ := (Finset.mem_filter.mp h1).2.2
    have hw1 := (Finset.mem_filter.mp h2).2 w
    rw [hw0] at hw1; exact zero_ne_one hw1
  have hdisj20 : Disjoint I₂ I₀ := Finset.disjoint_left.mpr fun i h2 h0 ↦ by
    have hne : Nonempty (W i) := Fintype.card_pos_iff.mp (by have := hcard i; omega)
    let w := Classical.arbitrary (W i)
    have hw1 := (Finset.mem_filter.mp h2).2 w
    have hw0 := (Finset.mem_filter.mp h0).2 w
    rw [hw0] at hw1; exact zero_ne_one hw1
  have hdisj10 : Disjoint I₁ I₀ := Finset.disjoint_left.mpr fun i h1 h0 ↦ by
    obtain ⟨w, hw1⟩ := (Finset.mem_filter.mp h1).2.1
    have hw0 := (Finset.mem_filter.mp h0).2 w
    rw [hw0] at hw1; exact zero_ne_one hw1
  have hcard_sum : I₂.card + I₁.card + I₀.card = Fintype.card ι := by
    have hunion : I₂ ∪ I₁ ∪ I₀ = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      rcases hpart i with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨hdisj20, hdisj10⟩),
      Finset.card_union_of_disjoint hdisj21]
  have hd_nonempty : 1 ≤ I₂.card + I₁.card := by
    have hex : ∃ x : Σ i, W i, d x = 1 := by
      by_contra hall
      push Not at hall
      apply hd
      ext x
      rcases zmod2_eq_zero_or_one_mp (d x) with h0 | h1
      · exact h0
      · exact (hall x h1).elim
    obtain ⟨⟨i, w⟩, hw⟩ := hex
    rcases hpart i with h | h | h
    · have : 0 < I₂.card := Finset.card_pos.mpr ⟨i, h⟩; omega
    · have : 0 < I₁.card := Finset.card_pos.mpr ⟨i, h⟩; omega
    · have hw0 := (Finset.mem_filter.mp h).2 w
      rw [hw0] at hw; exact (zero_ne_one hw).elim
  let R : Submodule (ZMod 2) ((Σ i, W i) → ZMod 2) := LinearMap.range M.mulVecLin
  have hrow_mem : ∀ x : Σ i, W i, M.row x ∈ R := by
    intro x
    refine ⟨Pi.single x 1, ?_⟩
    ext y
    have hsym : M.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_add, SimpleGraph.isSymm_adjMatrix,
        Matrix.diagonal_transpose]
    change (M *ᵥ Pi.single x 1) y = M x y
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have := congrFun (congrFun hsym y) x
    simpa [Matrix.transpose_apply] using this.symm
  have hrow_diff : ∀ (i : ι) (a b : W i),
      M.row ⟨i, a⟩ + M.row ⟨i, b⟩ = Pi.single ⟨i, a⟩ (d ⟨i, a⟩) + Pi.single ⟨i, b⟩ (d ⟨i, b⟩) := by
    intro i a b
    have hdiag_eq : ∀ x y : Σ k, W k,
        Matrix.diagonal d x y = (Pi.single x (d x) : (Σ k, W k) → ZMod 2) y := by
      intro x y
      by_cases h : x = y
      · subst h; simp
      · simp [Matrix.diagonal_apply_ne _ h, Pi.single_eq_of_ne (Ne.symm h)]
    ext ⟨j, u⟩
    simp only [M, Pi.add_apply, Matrix.row_apply, Matrix.add_apply, SimpleGraph.adjMatrix_apply,
      hdiag_eq, SimpleGraph.completeMultipartiteGraph, SimpleGraph.comap_adj, SimpleGraph.top_adj,
      G]
    have h1 : (if i ≠ j then (1 : ZMod 2) else 0) + (if i ≠ j then (1 : ZMod 2) else 0) = 0 :=
      zmod2_add_self_mp _
    let pa := (Pi.single (⟨i, a⟩ : Σ k, W k) (d ⟨i, a⟩) : (Σ k, W k) → ZMod 2) ⟨j, u⟩
    let pb := (Pi.single (⟨i, b⟩ : Σ k, W k) (d ⟨i, b⟩) : (Σ k, W k) → ZMod 2) ⟨j, u⟩
    change (if i ≠ j then (1 : ZMod 2) else 0) + pa +
      ((if i ≠ j then (1 : ZMod 2) else 0) + pb) = pa + pb
    calc (if i ≠ j then (1 : ZMod 2) else 0) + pa +
          ((if i ≠ j then (1 : ZMod 2) else 0) + pb)
        = ((if i ≠ j then (1 : ZMod 2) else 0) + (if i ≠ j then 1 else 0)) + (pa + pb) := by ring
      _ = pa + pb := by rw [h1, zero_add]
  have hex3 : ∀ i : ι, ∃ a b c : W i, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    intro i
    have h3 := hcard i
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (W i))
    have h2 : 2 ≤ (Finset.univ.erase a).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase a).card)
    have h1 : 1 ≤ ((Finset.univ.erase a).erase b).card := by
      rw [Finset.card_erase_of_mem hb]; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp h1
    exact ⟨a, b, c, (Finset.mem_erase.mp hb).1.symm,
      (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1.symm,
      (Finset.mem_erase.mp hc).1.symm⟩
  let I₀₁ : Finset ι := I₀ ∪ I₁
  have hdisj01 : Disjoint I₀ I₁ := hdisj10.symm
  have hcard01 : I₀₁.card = I₀.card + I₁.card := Finset.card_union_of_disjoint hdisj01
  have hmem01 : ∀ i : ι, i ∈ I₀₁ → ∃ z : W i, d ⟨i, z⟩ = 0 := by
    intro i hi
    rcases Finset.mem_union.mp hi with h0 | h1
    · have hne : Nonempty (W i) := Fintype.card_pos_iff.mp (by have := hcard i; omega)
      exact ⟨Classical.arbitrary (W i), (Finset.mem_filter.mp h0).2 _⟩
    · exact (Finset.mem_filter.mp h1).2.2
  let z₀₁ (i : I₀₁) : W i.1 := (hmem01 i.1 i.2).choose
  have hz₀₁ (i : I₀₁) : d ⟨i.1, z₀₁ i⟩ = 0 := (hmem01 i.1 i.2).choose_spec
  let w₁ (i : I₁) : W i.1 := (Finset.mem_filter.mp i.2).2.1.choose
  have hw₁ (i : I₁) : d ⟨i.1, w₁ i⟩ = 1 := (Finset.mem_filter.mp i.2).2.1.choose_spec
  let z₁ (i : I₁) : W i.1 := (Finset.mem_filter.mp i.2).2.2.choose
  have hz₁ (i : I₁) : d ⟨i.1, z₁ i⟩ = 0 := (Finset.mem_filter.mp i.2).2.2.choose_spec
  let a₂ (i : I₂) : W i.1 := (hex3 i.1).choose
  let b₂ (i : I₂) : W i.1 := (hex3 i.1).choose_spec.choose
  let c₂ (i : I₂) : W i.1 := (hex3 i.1).choose_spec.choose_spec.choose
  have hab₂ (i : I₂) : a₂ i ≠ b₂ i := (hex3 i.1).choose_spec.choose_spec.choose_spec.1
  have hac₂ (i : I₂) : a₂ i ≠ c₂ i := (hex3 i.1).choose_spec.choose_spec.choose_spec.2.1
  have hbc₂ (i : I₂) : b₂ i ≠ c₂ i := (hex3 i.1).choose_spec.choose_spec.choose_spec.2.2
  let T := (I₀₁ → ZMod 2) × (I₁ → ZMod 2) × (I₂ → ZMod 2 × ZMod 2)
  let π : ((Σ i, W i) → ZMod 2) →ₗ[ZMod 2] T :=
    { toFun := fun f ↦
        (fun i ↦ f ⟨i.1, z₀₁ i⟩,
         fun i ↦ f ⟨i.1, w₁ i⟩,
         fun i ↦ (f ⟨i.1, a₂ i⟩, f ⟨i.1, b₂ i⟩))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrank_ge : Module.finrank (ZMod 2) (R.map π) ≤ M.rank :=
    Submodule.finrank_map_le π R
  let eS (x : Σ k, W k) : (Σ k, W k) → ZMod 2 := Pi.single x 1
  have hmem_I₁ : ∀ i : I₁, ((0 : I₀₁ → ZMod 2), Pi.single i (1 : ZMod 2),
      (0 : I₂ → ZMod 2 × ZMod 2)) ∈ R.map π := by
    intro i
    refine ⟨M.row ⟨i.1, w₁ i⟩ + M.row ⟨i.1, z₁ i⟩, Submodule.add_mem _ (hrow_mem _) (hrow_mem _),
      ?_⟩
    rw [hrow_diff, hw₁ i, hz₁ i, Pi.single_zero, add_zero]
    ext j
    · change eS ⟨i.1, w₁ i⟩ ⟨j.1, z₀₁ j⟩ = 0
      refine Pi.single_eq_of_ne (fun h ↦ ?_) 1
      have hdw : d ⟨j.1, z₀₁ j⟩ = 1 := h ▸ hw₁ i
      rw [hz₀₁ j] at hdw; exact zero_ne_one hdw
    · change eS ⟨i.1, w₁ i⟩ ⟨j.1, w₁ j⟩ = (Pi.single i (1 : ZMod 2) : I₁ → ZMod 2) j
      by_cases hij : j = i
      · subst hij; simp [eS]
      · have hne : (⟨j.1, w₁ j⟩ : Σ k, W k) ≠ ⟨i.1, w₁ i⟩ := fun h ↦
          hij (Subtype.ext (congrArg Sigma.fst h))
        simp [eS, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hij]
    · change eS ⟨i.1, w₁ i⟩ ⟨j.1, a₂ j⟩ = 0
      refine Pi.single_eq_of_ne (fun h ↦ ?_) 1
      have heq : j.1 = i.1 := congrArg Sigma.fst h
      exact Finset.disjoint_left.mp hdisj21 j.2 (heq ▸ i.2)
    · change eS ⟨i.1, w₁ i⟩ ⟨j.1, b₂ j⟩ = 0
      refine Pi.single_eq_of_ne (fun h ↦ ?_) 1
      have heq : j.1 = i.1 := congrArg Sigma.fst h
      exact Finset.disjoint_left.mp hdisj21 j.2 (heq ▸ i.2)
  have hmem_I₂_first : ∀ i : I₂, ((0 : I₀₁ → ZMod 2), (0 : I₁ → ZMod 2),
      Pi.single i ((1 : ZMod 2), (0 : ZMod 2))) ∈ R.map π := by
    intro i
    refine ⟨M.row ⟨i.1, a₂ i⟩ + M.row ⟨i.1, c₂ i⟩, Submodule.add_mem _ (hrow_mem _) (hrow_mem _),
      ?_⟩
    have ha1 := (Finset.mem_filter.mp i.2).2 (a₂ i)
    have hc1 := (Finset.mem_filter.mp i.2).2 (c₂ i)
    rw [hrow_diff, ha1, hc1]
    ext j
    · change (eS ⟨i.1, a₂ i⟩ + eS ⟨i.1, c₂ i⟩) ⟨j.1, z₀₁ j⟩ = 0
      have hne : j.1 ≠ i.1 := fun h ↦ by
        rcases Finset.mem_union.mp j.2 with h0 | h1
        · exact Finset.disjoint_left.mp hdisj20 i.2 (h ▸ h0)
        · exact Finset.disjoint_left.mp hdisj21 i.2 (h ▸ h1)
      have h1 : (⟨j.1, z₀₁ j⟩ : Σ k, W k) ≠ ⟨i.1, a₂ i⟩ := fun h ↦ hne (congrArg Sigma.fst h)
      have h2 : (⟨j.1, z₀₁ j⟩ : Σ k, W k) ≠ ⟨i.1, c₂ i⟩ := fun h ↦ hne (congrArg Sigma.fst h)
      simp [eS, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
    · change (eS ⟨i.1, a₂ i⟩ + eS ⟨i.1, c₂ i⟩) ⟨j.1, w₁ j⟩ = 0
      have hne : j.1 ≠ i.1 := fun h ↦ Finset.disjoint_left.mp hdisj21 i.2 (h ▸ j.2)
      have h1 : (⟨j.1, w₁ j⟩ : Σ k, W k) ≠ ⟨i.1, a₂ i⟩ := fun h ↦ hne (congrArg Sigma.fst h)
      have h2 : (⟨j.1, w₁ j⟩ : Σ k, W k) ≠ ⟨i.1, c₂ i⟩ := fun h ↦ hne (congrArg Sigma.fst h)
      simp [eS, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
    · change (eS ⟨i.1, a₂ i⟩ + eS ⟨i.1, c₂ i⟩) ⟨j.1, a₂ j⟩ =
        ((Pi.single i ((1 : ZMod 2), (0 : ZMod 2)) : I₂ → ZMod 2 × ZMod 2) j).1
      by_cases hij : j = i
      · subst hij
        have hne : (⟨j.1, a₂ j⟩ : Σ k, W k) ≠ ⟨j.1, c₂ j⟩ := fun h ↦
          hac₂ j (eq_of_heq (Sigma.mk.inj h).2)
        simp [eS, Pi.single_eq_of_ne hne]
      · have hne1 : (⟨j.1, a₂ j⟩ : Σ k, W k) ≠ ⟨i.1, a₂ i⟩ := fun h ↦
          hij (Subtype.ext (congrArg Sigma.fst h))
        have hne2 : (⟨j.1, a₂ j⟩ : Σ k, W k) ≠ ⟨i.1, c₂ i⟩ := fun h ↦
          hij (Subtype.ext (congrArg Sigma.fst h))
        simp [eS, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2, Pi.single_eq_of_ne hij]
    · change (eS ⟨i.1, a₂ i⟩ + eS ⟨i.1, c₂ i⟩) ⟨j.1, b₂ j⟩ =
        ((Pi.single i ((1 : ZMod 2), (0 : ZMod 2)) : I₂ → ZMod 2 × ZMod 2) j).2
      by_cases hij : j = i
      · subst hij
        have hne1 : (⟨j.1, b₂ j⟩ : Σ k, W k) ≠ ⟨j.1, a₂ j⟩ := fun h ↦
          (hab₂ j).symm (eq_of_heq (Sigma.mk.inj h).2)
        have hne2 : (⟨j.1, b₂ j⟩ : Σ k, W k) ≠ ⟨j.1, c₂ j⟩ := fun h ↦
          hbc₂ j (eq_of_heq (Sigma.mk.inj h).2)
        simp [eS, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
      · have hne1 : (⟨j.1, b₂ j⟩ : Σ k, W k) ≠ ⟨i.1, a₂ i⟩ := fun h ↦
          hij (Subtype.ext (congrArg Sigma.fst h))
        have hne2 : (⟨j.1, b₂ j⟩ : Σ k, W k) ≠ ⟨i.1, c₂ i⟩ := fun h ↦
          hij (Subtype.ext (congrArg Sigma.fst h))
        simp [eS, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2, Pi.single_eq_of_ne hij]
  have hmem_I₂_second : ∀ i : I₂, ((0 : I₀₁ → ZMod 2), (0 : I₁ → ZMod 2),
      Pi.single i ((0 : ZMod 2), (1 : ZMod 2))) ∈ R.map π := by
    intro i
    refine ⟨M.row ⟨i.1, b₂ i⟩ + M.row ⟨i.1, c₂ i⟩, Submodule.add_mem _ (hrow_mem _) (hrow_mem _),
      ?_⟩
    have hb1 := (Finset.mem_filter.mp i.2).2 (b₂ i)
    have hc1 := (Finset.mem_filter.mp i.2).2 (c₂ i)
    rw [hrow_diff, hb1, hc1]
    ext j
    · change (eS ⟨i.1, b₂ i⟩ + eS ⟨i.1, c₂ i⟩) ⟨j.1, z₀₁ j⟩ = 0
      have hne : j.1 ≠ i.1 := fun h ↦ by
        rcases Finset.mem_union.mp j.2 with h0 | h1
        · exact Finset.disjoint_left.mp hdisj20 i.2 (h ▸ h0)
        · exact Finset.disjoint_left.mp hdisj21 i.2 (h ▸ h1)
      have h1 : (⟨j.1, z₀₁ j⟩ : Σ k, W k) ≠ ⟨i.1, b₂ i⟩ := fun h ↦ hne (congrArg Sigma.fst h)
      have h2 : (⟨j.1, z₀₁ j⟩ : Σ k, W k) ≠ ⟨i.1, c₂ i⟩ := fun h ↦ hne (congrArg Sigma.fst h)
      simp [eS, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
    · change (eS ⟨i.1, b₂ i⟩ + eS ⟨i.1, c₂ i⟩) ⟨j.1, w₁ j⟩ = 0
      have hne : j.1 ≠ i.1 := fun h ↦ Finset.disjoint_left.mp hdisj21 i.2 (h ▸ j.2)
      have h1 : (⟨j.1, w₁ j⟩ : Σ k, W k) ≠ ⟨i.1, b₂ i⟩ := fun h ↦ hne (congrArg Sigma.fst h)
      have h2 : (⟨j.1, w₁ j⟩ : Σ k, W k) ≠ ⟨i.1, c₂ i⟩ := fun h ↦ hne (congrArg Sigma.fst h)
      simp [eS, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
    · change (eS ⟨i.1, b₂ i⟩ + eS ⟨i.1, c₂ i⟩) ⟨j.1, a₂ j⟩ =
        ((Pi.single i ((0 : ZMod 2), (1 : ZMod 2)) : I₂ → ZMod 2 × ZMod 2) j).1
      by_cases hij : j = i
      · subst hij
        have hne1 : (⟨j.1, a₂ j⟩ : Σ k, W k) ≠ ⟨j.1, b₂ j⟩ := fun h ↦
          hab₂ j (eq_of_heq (Sigma.mk.inj h).2)
        have hne2 : (⟨j.1, a₂ j⟩ : Σ k, W k) ≠ ⟨j.1, c₂ j⟩ := fun h ↦
          hac₂ j (eq_of_heq (Sigma.mk.inj h).2)
        simp [eS, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
      · have hne1 : (⟨j.1, a₂ j⟩ : Σ k, W k) ≠ ⟨i.1, b₂ i⟩ := fun h ↦
          hij (Subtype.ext (congrArg Sigma.fst h))
        have hne2 : (⟨j.1, a₂ j⟩ : Σ k, W k) ≠ ⟨i.1, c₂ i⟩ := fun h ↦
          hij (Subtype.ext (congrArg Sigma.fst h))
        simp [eS, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2, Pi.single_eq_of_ne hij]
    · change (eS ⟨i.1, b₂ i⟩ + eS ⟨i.1, c₂ i⟩) ⟨j.1, b₂ j⟩ =
        ((Pi.single i ((0 : ZMod 2), (1 : ZMod 2)) : I₂ → ZMod 2 × ZMod 2) j).2
      by_cases hij : j = i
      · subst hij
        have hne : (⟨j.1, b₂ j⟩ : Σ k, W k) ≠ ⟨j.1, c₂ j⟩ := fun h ↦
          hbc₂ j (eq_of_heq (Sigma.mk.inj h).2)
        simp [eS, Pi.single_eq_of_ne hne]
      · have hne1 : (⟨j.1, b₂ j⟩ : Σ k, W k) ≠ ⟨i.1, b₂ i⟩ := fun h ↦
          hij (Subtype.ext (congrArg Sigma.fst h))
        have hne2 : (⟨j.1, b₂ j⟩ : Σ k, W k) ≠ ⟨i.1, c₂ i⟩ := fun h ↦
          hij (Subtype.ext (congrArg Sigma.fst h))
        simp [eS, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2, Pi.single_eq_of_ne hij]
  have hmem_tail : ∀ (u : I₁ → ZMod 2) (v : I₂ → ZMod 2 × ZMod 2),
      ((0 : I₀₁ → ZMod 2), u, v) ∈ R.map π := by
    intro u v
    have hdecomp : ((0 : I₀₁ → ZMod 2), u, v) =
        (∑ i : I₁, u i • ((0 : I₀₁ → ZMod 2), Pi.single i (1 : ZMod 2),
            (0 : I₂ → ZMod 2 × ZMod 2))) +
        (∑ i : I₂, (v i).1 • ((0 : I₀₁ → ZMod 2), (0 : I₁ → ZMod 2),
            Pi.single i ((1 : ZMod 2), (0 : ZMod 2)))) +
        (∑ i : I₂, (v i).2 • ((0 : I₀₁ → ZMod 2), (0 : I₁ → ZMod 2),
            Pi.single i ((0 : ZMod 2), (1 : ZMod 2)))) := by
      ext j
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [hdecomp]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hmem_I₁ i)
    · exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hmem_I₂_first i)
    · exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hmem_I₂_second i)
  let fstL : T →ₗ[ZMod 2] (I₀₁ → ZMod 2) := LinearMap.fst (ZMod 2) _ _
  let restr : R.map π →ₗ[ZMod 2] (I₀₁ → ZMod 2) := fstL.comp (R.map π).subtype
  have hker_dim : I₁.card + 2 * I₂.card ≤ Module.finrank (ZMod 2) (LinearMap.ker restr) := by
    let emb : ((I₁ → ZMod 2) × (I₂ → ZMod 2 × ZMod 2)) →ₗ[ZMod 2] LinearMap.ker restr :=
      { toFun := fun p ↦ ⟨⟨(0, p.1, p.2), hmem_tail p.1 p.2⟩, rfl⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective emb := by
      rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
      have h' := congrArg (fun x : LinearMap.ker restr ↦ x.1.1) h
      simp only [emb] at h'
      exact Prod.ext (congrArg (fun x : T ↦ x.2.1) h') (congrArg (fun x : T ↦ x.2.2) h')
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype] at hle
    have h2 : ∑ _ : I₂, Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 * I₂.card := by
      simp [Module.finrank_prod, Finset.sum_const, mul_comm]
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul, mul_one, h2] at hle
    exact hle
  have hmem_fst : ∀ i : I₀₁, (fun j : I₀₁ ↦ if j = i then (0 : ZMod 2) else 1) ∈
      LinearMap.range restr := by
    intro i
    refine ⟨⟨π (M.row ⟨i.1, z₀₁ i⟩), ⟨M.row ⟨i.1, z₀₁ i⟩, hrow_mem _, rfl⟩⟩, ?_⟩
    ext j
    change M ⟨i.1, z₀₁ i⟩ ⟨j.1, z₀₁ j⟩ = if j = i then 0 else 1
    simp only [M, Matrix.add_apply, SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply,
      SimpleGraph.completeMultipartiteGraph, SimpleGraph.comap_adj, SimpleGraph.top_adj, G]
    by_cases hij : j = i
    · subst hij; simp [hz₀₁ j]
    · have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h.symm)
      have hne' : (⟨i.1, z₀₁ i⟩ : Σ k, W k) ≠ ⟨j.1, z₀₁ j⟩ := fun h ↦
        hne (congrArg Sigma.fst h)
      simp [hij, hne, hne']
  have hsum_all_one : ∀ i j : I₀₁,
      Pi.single i (1 : ZMod 2) + Pi.single j 1 ∈ LinearMap.range restr := by
    intro i j
    have h := Submodule.add_mem _ (hmem_fst i) (hmem_fst j)
    convert h using 1
    ext k
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all [zmod2_add_self_mp]
  have hfull_of_one : (fun _ : I₀₁ ↦ (1 : ZMod 2)) ∈ LinearMap.range restr →
      Module.finrank (ZMod 2) (LinearMap.range restr) = I₀₁.card := by
    intro hone
    have htop : LinearMap.range restr = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hsingle : ∀ i : I₀₁, Pi.single i (1 : ZMod 2) ∈ LinearMap.range restr := by
        intro i
        have h := Submodule.add_mem _ hone (hmem_fst i)
        convert h using 1
        ext j
        by_cases hji : j = i <;> simp [hji, zmod2_add_self_mp]
      have hdecomp : v = ∑ i : I₀₁, v i • Pi.single i (1 : ZMod 2) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hdecomp]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hsingle i)
    rw [htop, finrank_top, Module.finrank_pi_fintype]
    simp
  have hdim_rn := LinearMap.finrank_range_add_finrank_ker restr
  by_cases hI₂ : I₂.Nonempty
  · obtain ⟨i₂, hi₂⟩ := hI₂
    have hone : (fun _ : I₀₁ ↦ (1 : ZMod 2)) ∈ LinearMap.range restr := by
      refine ⟨⟨π (M.row ⟨i₂, a₂ ⟨i₂, hi₂⟩⟩), ⟨M.row ⟨i₂, a₂ ⟨i₂, hi₂⟩⟩, hrow_mem _, rfl⟩⟩, ?_⟩
      ext j
      change M ⟨i₂, a₂ ⟨i₂, hi₂⟩⟩ ⟨j.1, z₀₁ j⟩ = 1
      have hne : i₂ ≠ j.1 := fun h ↦ by
        rcases Finset.mem_union.mp j.2 with h0 | h1
        · exact Finset.disjoint_left.mp hdisj20 hi₂ (h ▸ h0)
        · exact Finset.disjoint_left.mp hdisj21 hi₂ (h ▸ h1)
      have hne' : (⟨i₂, a₂ ⟨i₂, hi₂⟩⟩ : Σ k, W k) ≠ ⟨j.1, z₀₁ j⟩ := fun h ↦
        hne (congrArg Sigma.fst h)
      simp [M, SimpleGraph.completeMultipartiteGraph, hne, hne', G]
    have hrange := hfull_of_one hone
    have hI₂_pos : 1 ≤ I₂.card := Finset.card_pos.mpr ⟨i₂, hi₂⟩
    have hmap_dim : Module.finrank (ZMod 2) (R.map π) =
        Module.finrank (ZMod 2) (LinearMap.range restr) +
          Module.finrank (ZMod 2) (LinearMap.ker restr) := by
      simpa using hdim_rn.symm
    split_ifs <;> (change _ ≤ M.rank; omega)
  · rw [Finset.not_nonempty_iff_eq_empty] at hI₂
    have hI₂_zero : I₂.card = 0 := by rw [hI₂, Finset.card_empty]
    have hcard01_eq : I₀₁.card = Fintype.card ι := by omega
    by_cases heven : Even (Fintype.card ι)
    · have hone : (fun _ : I₀₁ ↦ (1 : ZMod 2)) ∈ LinearMap.range restr := by
        have hsum := Submodule.sum_mem (LinearMap.range restr) (t := Finset.univ)
          fun i _ ↦ hmem_fst i
        convert hsum using 1
        ext j
        simp only [Finset.sum_apply]
        have hcard_ne : (∑ i : I₀₁, if j = i then (0 : ZMod 2) else 1) =
            ((Fintype.card I₀₁ - 1 : ℕ) : ZMod 2) := by
          have : (∑ i : I₀₁, if j = i then (0 : ZMod 2) else 1) =
              ∑ i ∈ Finset.univ.erase j, (1 : ZMod 2) := by
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
            simp only [↓reduceIte, add_zero]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp [(Finset.mem_erase.mp hi).1.symm]
          rw [this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
            Finset.card_univ, nsmul_eq_mul, mul_one]
        rw [hcard_ne, Fintype.card_coe, hcard01_eq]
        rcases heven with ⟨k, hk⟩
        have hkpos : 1 ≤ k := by omega
        have hodd : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
        rw [show Fintype.card ι = 2 * k by omega, hodd]
        push_cast
        have : (2 : ZMod 2) = 0 := rfl
        rw [this, zero_mul, zero_add]
      have hrange := hfull_of_one hone
      have hmap_dim : Module.finrank (ZMod 2) (R.map π) =
          Module.finrank (ZMod 2) (LinearMap.range restr) +
            Module.finrank (ZMod 2) (LinearMap.ker restr) := by
        simpa using hdim_rn.symm
      simp only [heven, ↓reduceIte]
      change _ ≤ M.rank
      omega
    · have hne01 : Nonempty I₀₁ := Fintype.card_pos_iff.mp (by rw [Fintype.card_coe]; omega)
      let i₀ : I₀₁ := Classical.arbitrary I₀₁
      let emb : ({ i : I₀₁ // i ≠ i₀ } → ZMod 2) →ₗ[ZMod 2] LinearMap.range restr :=
        { toFun := fun f ↦
            ⟨∑ i : { i : I₀₁ // i ≠ i₀ }, f i • (Pi.single i.1 (1 : ZMod 2) + Pi.single i₀ 1),
              Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hsum_all_one i.1 i₀)⟩
          map_add' := fun f g ↦ by
            apply Subtype.ext
            ext j
            simp only [Submodule.coe_add, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul]
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          map_smul' := fun c f ↦ by
            apply Subtype.ext
            ext j
            simp only [SetLike.val_smul, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
              RingHom.id_apply]
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      have hinj : Function.Injective emb := by
        intro f g hfg
        ext ⟨j, hj⟩
        have hval := congrFun (congrArg Subtype.val hfg) j
        simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
          Pi.add_apply, smul_eq_mul, Pi.single_apply, hj, ↓reduceIte, add_zero] at hval
        have hsimp : ∀ h : { i : I₀₁ // i ≠ i₀ } → ZMod 2,
            (∑ x : { i : I₀₁ // i ≠ i₀ }, h x * if j = x.1 then 1 else 0) = h ⟨j, hj⟩ := by
          intro h
          rw [Finset.sum_eq_single ⟨j, hj⟩]
          · simp
          · intro x _ hne
            have hxj : j ≠ x.1 := fun heq ↦ hne (Subtype.ext heq.symm)
            simp [hxj]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rwa [hsimp f, hsimp g] at hval
      have hrange : I₀₁.card - 1 ≤ Module.finrank (ZMod 2) (LinearMap.range restr) := by
        have hle := LinearMap.finrank_le_finrank_of_injective hinj
        rw [Module.finrank_pi_fintype] at hle
        simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          mul_one] at hle
        have h1 : Fintype.card { i : I₀₁ // i = i₀ } = 1 := Fintype.card_ofSubsingleton ⟨i₀, rfl⟩
        have h2 := Fintype.card_subtype_compl (fun i : I₀₁ ↦ i = i₀)
        change Fintype.card { i : I₀₁ // i ≠ i₀ } =
          Fintype.card I₀₁ - Fintype.card { i : I₀₁ // i = i₀ } at h2
        rw [Fintype.card_coe] at h2
        omega
      have hmap_dim : Module.finrank (ZMod 2) (R.map π) =
          Module.finrank (ZMod 2) (LinearMap.range restr) +
            Module.finrank (ZMod 2) (LinearMap.ker restr) := by
        simpa using hdim_rn.symm
      simp only [heven, ↓reduceIte]
      change _ ≤ M.rank
      omega

/-- **Table 1 — Sharp Classification for Complete $m$-Partite Graphs (`main.tex:208`)**:
When every part has size `≥ 3` and `m ≥ 2` is even, $\mathbb{c}_2(K_{n_1, \dots, n_m}) = m + 1$;
when every part has size `≥ 3` and `m ≥ 3` is odd, $\mathbb{c}_2(K_{n_1, \dots, n_m}) = m$. -/
theorem scNumber_completeMultipartiteGraph_of_card_ge_three {ι : Type*} [Fintype ι]
    (W : ι → Type*) [∀ i, Fintype (W i)] (hcard : ∀ i : ι, 3 ≤ Fintype.card (W i))
    (hm : 2 ≤ Fintype.card ι) :
    scNumber (SimpleGraph.completeMultipartiteGraph W) =
      if Even (Fintype.card ι) then Fintype.card ι + 1 else Fintype.card ι := by
  classical
  let G := SimpleGraph.completeMultipartiteGraph W
  have hge : Fintype.card ι + (if Even (Fintype.card ι) then 1 else 0) ≤ scNumber G := by
    obtain ⟨S, hS, hScard⟩ := exists_isSCSystem_card_eq G
    rw [isSCSystem_iff] at hS
    let M : Matrix (Σ i, W i) (Σ i, W i) (ZMod 2) :=
      ∑ A ∈ S, Matrix.vecMulVec (indVecMP A) (indVecMP A)
    have hMmem : M ∈ G.symmPattern (ZMod 2) := by
      rw [SimpleGraph.mem_symmPattern_iff]
      refine ⟨?_, ?_⟩
      · rw [Matrix.IsSymm, Matrix.transpose_sum]
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        ext u v; simp [Matrix.vecMulVec_apply, mul_comm]
      · intro u v huv
        have hMuv : M u v = if G.Adj u v then 1 else 0 := by
          have h1 := scSystemGraph_adjMatrix_zmod2 S huv
          rw [SimpleGraph.adjMatrix_apply] at h1
          simp only [hS] at h1
          simpa only [M, Matrix.sum_apply, Matrix.vecMulVec_apply, indVecMP_apply] using h1.symm
        rw [hMuv]
        by_cases hadj : G.Adj u v <;> simp [hadj]
    obtain ⟨d, hdM⟩ := (mem_symmPattern_zmod2_iff G).mp hMmem
    by_cases hd0 : d = 0
    · have hS_pos : 1 ≤ S.card := by
        by_contra h0
        have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hSe
        obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
        have hni : Nonempty (W i) := Fintype.card_pos_iff.mp (by have := hcard i; omega)
        have hnj : Nonempty (W j) := Fintype.card_pos_iff.mp (by have := hcard j; omega)
        have hadj : G.Adj ⟨i, Classical.arbitrary (W i)⟩ ⟨j, Classical.arbitrary (W j)⟩ := hij
        rw [← hS, scSystemGraph_empty] at hadj
        exact hadj
      have hsum_zero : ∑ A ∈ S, indVecMP A = 0 := by
        ext u
        have hdiag : M u u = 0 := by
          simp [hdM, hd0, SimpleGraph.adjMatrix_apply]
        have : M u u = ∑ A ∈ S, indVecMP A u := by
          simp only [M, Matrix.sum_apply, Matrix.vecMulVec_apply]
          refine Finset.sum_congr rfl fun A _ ↦ zmod2_mul_self_mp _
        rw [Finset.sum_apply, ← this, hdiag, Pi.zero_apply]
      obtain ⟨A₀, hA₀⟩ := Finset.card_pos.mp hS_pos
      have hA₀_eq : indVecMP A₀ = ∑ A ∈ S.erase A₀, indVecMP A := by
        have h1 := Finset.add_sum_erase S indVecMP hA₀
        rw [hsum_zero] at h1
        ext u
        have hu := congrFun h1 u
        simp only [Pi.add_apply, Pi.zero_apply] at hu
        have hz := zmod2_add_self_mp (indVecMP A₀ u)
        calc indVecMP A₀ u = indVecMP A₀ u + 0 := by ring
          _ = indVecMP A₀ u + (indVecMP A₀ u + (∑ A ∈ S.erase A₀, indVecMP A) u) := by rw [hu]
          _ = (indVecMP A₀ u + indVecMP A₀ u) + (∑ A ∈ S.erase A₀, indVecMP A) u := by ring
          _ = (∑ A ∈ S.erase A₀, indVecMP A) u := by rw [hz, zero_add]
      let S' : Finset (Finset (Σ i, W i)) := S.erase A₀
      let φ : (S' → ZMod 2) →ₗ[ZMod 2] ((Σ i, W i) → ZMod 2) :=
        { toFun := fun c ↦ ∑ B : S', c B • indVecMP B.1
          map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, mul_smul] }
      have hrange_le : LinearMap.range M.mulVecLin ≤ LinearMap.range φ := by
        rintro _ ⟨x, rfl⟩
        change (∑ A ∈ S, Matrix.vecMulVec (indVecMP A) (indVecMP A)) *ᵥ x ∈ _
        rw [Matrix.sum_mulVec]
        refine Submodule.sum_mem _ fun A hA ↦ ?_
        rw [vecMulVec_mulVec_mp]
        refine Submodule.smul_mem _ _ ?_
        by_cases hAA : A = A₀
        · subst hAA
          rw [hA₀_eq]
          refine ⟨fun _ ↦ 1, ?_⟩
          change (∑ B : S', (1 : ZMod 2) • indVecMP B.1) = ∑ B ∈ S', indVecMP B
          simp only [one_smul]
          exact Finset.sum_coe_sort S' indVecMP
        · have hmem : A ∈ S' := Finset.mem_erase.mpr ⟨hAA, hA⟩
          refine ⟨(Pi.single ⟨A, hmem⟩ (1 : ZMod 2) : S' → ZMod 2), ?_⟩
          change (∑ B : S', (Pi.single ⟨A, hmem⟩ (1 : ZMod 2) : S' → ZMod 2) B • indVecMP B.1) =
            indVecMP A
          rw [Finset.sum_eq_single ⟨A, hmem⟩]
          · simp
          · intro b _ hb; simp [Pi.single_eq_of_ne hb]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hMrank_le : M.rank ≤ S.card - 1 := by
        calc M.rank ≤ Module.finrank (ZMod 2) (LinearMap.range φ) :=
              Submodule.finrank_mono hrange_le
          _ ≤ Module.finrank (ZMod 2) (S' → ZMod 2) := LinearMap.finrank_range_le φ
          _ = S'.card := by simp
          _ = S.card - 1 := Finset.card_erase_of_mem hA₀
      have hM_adj : M = G.adjMatrix (ZMod 2) := by
        rw [hdM, hd0]; ext u v; simp
      have hwne : ∀ i : ι, Nonempty (W i) := fun i ↦
        Fintype.card_pos_iff.mp (by have := hcard i; omega)
      let w₀ (i : ι) : W i := @Classical.arbitrary (W i) (hwne i)
      let proj : ((Σ i, W i) → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) :=
        { toFun := fun f i ↦ f ⟨i, w₀ i⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hmem_row : ∀ i : ι, (fun j : ι ↦ if j = i then (0 : ZMod 2) else 1) ∈
          (LinearMap.range M.mulVecLin).map proj := by
        intro i
        refine ⟨M *ᵥ Pi.single ⟨i, w₀ i⟩ 1, ⟨Pi.single ⟨i, w₀ i⟩ 1, rfl⟩, ?_⟩
        ext j
        change (M *ᵥ Pi.single ⟨i, w₀ i⟩ 1) ⟨j, w₀ j⟩ = if j = i then 0 else 1
        simp only [hM_adj, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, SimpleGraph.adjMatrix_apply,
          SimpleGraph.completeMultipartiteGraph, SimpleGraph.comap_adj, SimpleGraph.top_adj, G]
        by_cases hji : j = i <;> simp [hji]
      have hMrank_ge : (if Even (Fintype.card ι) then Fintype.card ι else Fintype.card ι - 1) ≤
          M.rank := by
        have hproj_le := Submodule.finrank_map_le proj (LinearMap.range M.mulVecLin)
        by_cases heven : Even (Fintype.card ι)
        · simp only [heven, ↓reduceIte]
          have hone : (fun _ : ι ↦ (1 : ZMod 2)) ∈ (LinearMap.range M.mulVecLin).map proj := by
            have hsum := Submodule.sum_mem ((LinearMap.range M.mulVecLin).map proj)
              (t := Finset.univ) fun i _ ↦ hmem_row i
            convert hsum using 1
            ext j
            simp only [Finset.sum_apply]
            have hcard_ne : (∑ i : ι, if j = i then (0 : ZMod 2) else 1) =
                ((Fintype.card ι - 1 : ℕ) : ZMod 2) := by
              have : (∑ i : ι, if j = i then (0 : ZMod 2) else 1) =
                  ∑ i ∈ Finset.univ.erase j, (1 : ZMod 2) := by
                rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
                simp only [↓reduceIte, add_zero]
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                simp [(Finset.mem_erase.mp hi).1.symm]
              rw [this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
                Finset.card_univ, nsmul_eq_mul, mul_one]
            rw [hcard_ne]
            rcases heven with ⟨k, hk⟩
            have hodd : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
            rw [show Fintype.card ι = 2 * k by omega, hodd]
            push_cast
            have : (2 : ZMod 2) = 0 := rfl
            rw [this, zero_mul, zero_add]
          have htop : (LinearMap.range M.mulVecLin).map proj = ⊤ := by
            rw [eq_top_iff]
            intro v _
            have hsingle : ∀ i : ι, Pi.single i (1 : ZMod 2) ∈
                (LinearMap.range M.mulVecLin).map proj := by
              intro i
              have h := Submodule.add_mem _ hone (hmem_row i)
              convert h using 1
              ext j; by_cases hji : j = i <;> simp [hji, zmod2_add_self_mp]
            rw [show v = ∑ i : ι, v i • Pi.single i (1 : ZMod 2) by
              ext j; simp [Finset.sum_apply, Pi.single_apply]]
            exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hsingle i)
          rw [htop, finrank_top, Module.finrank_pi_fintype] at hproj_le
          simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul,
            mul_one] at hproj_le
          exact hproj_le
        · simp only [heven, ↓reduceIte]
          have hneι : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
          let i₀ : ι := Classical.arbitrary ι
          have hpair : ∀ i : ι, Pi.single i (1 : ZMod 2) + Pi.single i₀ 1 ∈
              (LinearMap.range M.mulVecLin).map proj := by
            intro i
            have h := Submodule.add_mem _ (hmem_row i) (hmem_row i₀)
            convert h using 1
            ext j
            simp only [Pi.add_apply, Pi.single_apply]
            by_cases hji : j = i <;> by_cases hji0 : j = i₀ <;> simp_all [zmod2_add_self_mp]
          let emb : ({ i : ι // i ≠ i₀ } → ZMod 2) →ₗ[ZMod 2]
              (LinearMap.range M.mulVecLin).map proj :=
            { toFun := fun f ↦
                ⟨∑ i : { i : ι // i ≠ i₀ }, f i • (Pi.single i.1 (1 : ZMod 2) + Pi.single i₀ 1),
                  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hpair i.1)⟩
              map_add' := fun f g ↦ by
                apply Subtype.ext
                ext j
                simp only [Submodule.coe_add, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
                  smul_eq_mul]
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
              map_smul' := fun c f ↦ by
                apply Subtype.ext
                ext j
                simp only [SetLike.val_smul, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
                  RingHom.id_apply]
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring }
          have hinj : Function.Injective emb := by
            intro f g hfg
            ext ⟨j, hj⟩
            have hval := congrFun (congrArg Subtype.val hfg) j
            simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
              Pi.add_apply, smul_eq_mul, Pi.single_apply, hj, ↓reduceIte, add_zero] at hval
            have hsimp : ∀ h : { i : ι // i ≠ i₀ } → ZMod 2,
                (∑ x : { i : ι // i ≠ i₀ }, h x * if j = x.1 then 1 else 0) = h ⟨j, hj⟩ := by
              intro h
              rw [Finset.sum_eq_single ⟨j, hj⟩]
              · simp
              · intro x _ hne; simp [show j ≠ x.1 from fun heq ↦ hne (Subtype.ext heq.symm)]
              · intro hmem; exact (hmem (Finset.mem_univ _)).elim
            rwa [hsimp f, hsimp g] at hval
          have hle := (LinearMap.finrank_le_finrank_of_injective hinj).trans hproj_le
          rw [Module.finrank_pi_fintype] at hle
          simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul,
            mul_one] at hle
          have h1 : Fintype.card { i : ι // i = i₀ } = 1 := Fintype.card_ofSubsingleton ⟨i₀, rfl⟩
          have h2 := Fintype.card_subtype_compl (fun i : ι ↦ i = i₀)
          change Fintype.card { i : ι // i ≠ i₀ } =
            Fintype.card ι - Fintype.card { i : ι // i = i₀ } at h2
          change Fintype.card { i : ι // i ≠ i₀ } ≤ M.rank at hle
          omega
      split_ifs at hMrank_ge ⊢ <;> omega
    · have h1 := rank_completeMultipartite_add_diag_ge W hcard d hd0
      dsimp only at h1
      have h2 : M.rank ≤ S.card := rank_sum_vecMulVec_le_mp S indVecMP
      change Fintype.card ι + (if Even (Fintype.card ι) then 1 else 0) ≤
        (G.adjMatrix (ZMod 2) + Matrix.diagonal d).rank at h1
      rw [← hdM] at h1
      omega
  dsimp only [G] at hge
  by_cases heven : Even (Fintype.card ι)
  · simp only [heven, ↓reduceIte] at hge ⊢
    have hle := scNumber_completeMultipartiteGraph_le W
    omega
  · simp only [heven, ↓reduceIte] at hge ⊢
    have hodd : Odd (Fintype.card ι) := Nat.not_even_iff_odd.mp heven
    have hle := scNumber_completeMultipartiteGraph_le_of_odd W hodd
    omega

/-- **Table 1 — Complete Bipartite Graph Exact Value (`main.tex:179, 208`)**:
When both parts have size `≥ 3`, $\mathbb{c}_2(K_{a, b}) = 3$. -/
theorem scNumber_completeBipartiteGraph_eq_three {A : Type u} {B : Type v} [Fintype A] [Fintype B]
    (hA : 3 ≤ Fintype.card A) (hB : 3 ≤ Fintype.card B) :
    scNumber (completeBipartiteGraph A B) = 3 := by
  let W : Fin 2 → Type (max u v) := fun i ↦ match i with
    | ⟨0, _⟩ => ULift.{v} A
    | ⟨1, _⟩ => ULift.{u} B
  let : ∀ i : Fin 2, Fintype (W i) := fun i ↦ match i with
    | ⟨0, _⟩ => inferInstanceAs (Fintype (ULift.{v} A))
    | ⟨1, _⟩ => inferInstanceAs (Fintype (ULift.{u} B))
  have hcard : ∀ i : Fin 2, 3 ≤ Fintype.card (W i) := by
    intro i
    fin_cases i
    · simpa [W] using hA
    · simpa [W] using hB
  let e : (A ⊕ B) ≃ Σ i : Fin 2, W i :=
    { toFun := Sum.elim (fun a ↦ ⟨0, ULift.up a⟩) (fun b ↦ ⟨1, ULift.up b⟩)
      invFun := fun p ↦ match p with
        | ⟨⟨0, _⟩, a⟩ => Sum.inl a.down
        | ⟨⟨1, _⟩, b⟩ => Sum.inr b.down
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun p ↦ by
        rcases p with ⟨i, x⟩
        fin_cases i <;> rfl }
  have hiso : completeBipartiteGraph A B ≃g SimpleGraph.completeMultipartiteGraph W :=
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        cases x <;> cases y <;> simp [e, SimpleGraph.completeMultipartiteGraph] }
  rw [scNumber_iso_eq hiso, scNumber_completeMultipartiteGraph_of_card_ge_three W hcard (by simp)]
  simp

/-- The corona repeater graph $K_m \circ K_1$ on `Bool × Fin m`: core vertices `(false, i)` form
a clique $K_m$ and each leaf `(true, i)` is adjacent solely to its paired core vertex `(false, i)`
(Azuma–Tamaki–Lo 2015, *Nature Communications* 6:6787). -/
def coronaRepeaterGraph (m : ℕ) : SimpleGraph (Bool × Fin m) where
  Adj u v :=
    (u.1 = false ∧ v.1 = false ∧ u.2 ≠ v.2) ∨
    (u.1 = false ∧ v.1 = true ∧ u.2 = v.2) ∨
    (u.1 = true ∧ v.1 = false ∧ u.2 = v.2)
  symm := ⟨fun ⟨a, i⟩ ⟨b, j⟩ h ↦ by
    rcases h with ⟨rfl, rfl, hne⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, hne.symm⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  loopless := ⟨fun ⟨a, i⟩ h ↦ by
    rcases h with ⟨_, _, hne⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · exact hne rfl
    · exact Bool.false_ne_true (h1.symm.trans h2)
    · exact Bool.false_ne_true (h2.symm.trans h1)⟩

/-- **Table 1 — Repeater Graph Clarification (`main.tex:206, 329`)**:
While the biclique repeater graph $K_{m,m}$ (`main.tex:329`) satisfies $\mathbb{c}_2(K_{m,m}) \le 3$
(`scNumber_completeBipartiteGraph_le_three`), the full leaf-attached Azuma–Tamaki–Lo repeater
graph $K_m \circ K_1$ has $\mathbb{c}_2(K_m \circ K_1) \ge m$ (proved via the $m \times m$
identity leaf-core off-diagonal submatrix), hence $> 3$ for $m \ge 4$. -/
theorem le_scNumber_coronaRepeaterGraph (m : ℕ) : m ≤ scNumber (coronaRepeaterGraph m) := by
  classical
  refine le_trans ?_ (minRank_le_scNumber (coronaRepeaterGraph m))
  rw [SimpleGraph.le_minRank_iff]
  intro M hM
  obtain ⟨d, rfl⟩ := (mem_symmPattern_zmod2_iff (coronaRepeaterGraph m)).mp hM
  let M₀ := (coronaRepeaterGraph m).adjMatrix (ZMod 2) + Matrix.diagonal d
  let f : Fin m → Bool × Fin m := fun i ↦ (true, i)
  let g : Fin m → Bool × Fin m := fun j ↦ (false, j)
  have hsub : M₀.submatrix f g = (1 : Matrix (Fin m) (Fin m) (ZMod 2)) := by
    ext i j
    simp only [M₀, Matrix.submatrix_apply, Matrix.add_apply, SimpleGraph.adjMatrix_apply,
      Matrix.diagonal_apply, f, g, Matrix.one_apply]
    have hne : ((true, i) : Bool × Fin m) ≠ (false, j) := by simp
    have hadj : (coronaRepeaterGraph m).Adj (true, i) (false, j) ↔ i = j := by
      simp [coronaRepeaterGraph]
    simp only [hne, ↓reduceIte, add_zero, hadj]
  let pushG : (Fin m → ZMod 2) →ₗ[ZMod 2] (Bool × Fin m → ZMod 2) :=
    { toFun := fun x p ↦ if p.1 = false then x p.2 else 0
      map_add' := fun _ _ ↦ by ext p; by_cases hp : p.1 = false <;> simp [hp]
      map_smul' := fun _ _ ↦ by ext p; by_cases hp : p.1 = false <;> simp [hp] }
  let pullF : (Bool × Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun y i ↦ y (true, i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcomp : pullF.comp (M₀.mulVecLin.comp pushG) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    ext i
    simp only [LinearMap.comp_apply, LinearMap.id_apply, pullF, pushG, Matrix.mulVecLin_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Bool.true_eq_false, ↓reduceIte, mul_zero, Finset.sum_const_zero,
      zero_add]
    have : ∀ j : Fin m, M₀ (true, i) (false, j) = (1 : Matrix (Fin m) (Fin m) (ZMod 2)) i j :=
      fun j ↦ congrFun (congrFun hsub i) j
    simp [this, Matrix.one_apply]
  have hsurj : Function.Surjective (pullF.comp (M₀.mulVecLin.comp pushG)) := by
    rw [hcomp]; exact Function.surjective_id
  have hrange_top : LinearMap.range (pullF.comp (M₀.mulVecLin.comp pushG)) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hle_range : Submodule.map M₀.mulVecLin (LinearMap.range pushG) ≤
      LinearMap.range M₀.mulVecLin := by
    rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩
  calc m = Module.finrank (ZMod 2) (Fin m → ZMod 2) := by simp
    _ = Module.finrank (ZMod 2) (LinearMap.range (pullF.comp (M₀.mulVecLin.comp pushG))) := by
        rw [hrange_top, finrank_top]
    _ = Module.finrank (ZMod 2)
          (Submodule.map pullF (Submodule.map M₀.mulVecLin (LinearMap.range pushG))) := by
        rw [LinearMap.range_comp, LinearMap.range_comp]
    _ ≤ Module.finrank (ZMod 2) (Submodule.map M₀.mulVecLin (LinearMap.range pushG)) :=
        Submodule.finrank_map_le _ _
    _ ≤ Module.finrank (ZMod 2) (LinearMap.range M₀.mulVecLin) :=
        Submodule.finrank_mono hle_range

end Papers.arxiv_2308_13700
